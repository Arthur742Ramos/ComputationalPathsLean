/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Galois connections, closure operators and fixed points

Galois connections between types with a relation `≤`, the closure and interior operators they
induce, Galois insertions, closure operators, morphisms of connections, and the theorem of
Knaster and Tarski on complete lattices.  Equalities are stated as computational paths.

## Key Results

- `GaloisConn`, `closureOp`, `interiorOp`, `gcToClosureOp`: the closure operator of a connection
- `gcToAdjHom`: a connection satisfies `f a ≤ b ↔ a ≤ g b`
- `knaster_tarski`, `gfp_fixpoint`: a monotone map on a complete lattice has a least and a
  greatest fixed point, `lfp` and `gfp`
- `kleene_below_lfp`: the iterates of the map at the bottom element lie below `lfp`
- `lfp_natStep`, `gfp_natStep`: a monotone map on predicates for which the two differ
-/

namespace ComputationalPaths.Path.Algebra.GaloisConnectionDeep

open ComputationalPaths.Path

universe u v w

-- ============================================================================
-- Section 1: Poset Structure via Paths
-- ============================================================================

/-- A witness of an ordering relation. -/
structure LeWitness {A : Type u} (leq : A → A → Prop) (a b : A) where
  evidence : leq a b

/-- Monotone map between ordered types. -/
structure MonotoneMap (A : Type u) (B : Type v)
    (leA : A → A → Prop) (leB : B → B → Prop) where
  func : A → B
  mono : ∀ {a₁ a₂ : A}, leA a₁ a₂ → leB (func a₁) (func a₂)

-- ============================================================================
-- Section 2: Galois Connection Core
-- ============================================================================

/-- A Galois connection (f, g) between two types with order relations,
    with transitivity built in for compositional reasoning. -/
structure GaloisConn (A : Type u) (B : Type v)
    (leA : A → A → Prop) (leB : B → B → Prop) where
  lower : A → B
  upper : B → A
  unit   : ∀ (a : A), leA a (upper (lower a))
  counit : ∀ (b : B), leB (lower (upper b)) b
  lower_mono : ∀ {a₁ a₂ : A}, leA a₁ a₂ → leB (lower a₁) (lower a₂)
  upper_mono : ∀ {b₁ b₂ : B}, leB b₁ b₂ → leA (upper b₁) (upper b₂)
  transA : ∀ {a b c : A}, leA a b → leA b c → leA a c
  transB : ∀ {a b c : B}, leB a b → leB b c → leB a c

variable {A : Type u} {B : Type v} {C : Type w}
variable {leA : A → A → Prop} {leB : B → B → Prop} {leC : C → C → Prop}

-- ============================================================================
-- Section 3: Closure Operator from Galois Connection
-- ============================================================================

/-- The closure operator g . f derived from a Galois connection. -/
noncomputable def closureOp (gc : GaloisConn A B leA leB) : A → A :=
  fun a => gc.upper (gc.lower a)

-- Theorem 1: Path witness: closure operator definition
noncomputable def closureOp_def (gc : GaloisConn A B leA leB) (a : A) :
    Path (closureOp gc a) (gc.upper (gc.lower a)) :=
  Path.refl (closureOp gc a)

-- Theorem 2: Extensivity of closure
theorem closure_extensive (gc : GaloisConn A B leA leB) (a : A) :
    leA a (closureOp gc a) :=
  gc.unit a

-- Theorem 3: Monotonicity of closure
theorem closure_monotone (gc : GaloisConn A B leA leB)
    {a₁ a₂ : A} (h : leA a₁ a₂) : leA (closureOp gc a₁) (closureOp gc a₂) :=
  gc.upper_mono (gc.lower_mono h)

-- Theorem 4: Path witness for closure composition
noncomputable def closure_comp_path (gc : GaloisConn A B leA leB) (a : A) :
    Path (closureOp gc a) (gc.upper (gc.lower a)) :=
  Path.refl _

-- ============================================================================
-- Section 4: Interior Operator (Dual)
-- ============================================================================

/-- The interior operator f . g (dual of closure). -/
noncomputable def interiorOp (gc : GaloisConn A B leA leB) : B → B :=
  fun b => gc.lower (gc.upper b)

-- Theorem 5: Interior definition path
noncomputable def interiorOp_def (gc : GaloisConn A B leA leB) (b : B) :
    Path (interiorOp gc b) (gc.lower (gc.upper b)) :=
  Path.refl _

-- Theorem 6: Co-extensivity of interior
theorem interior_coextensive (gc : GaloisConn A B leA leB) (b : B) :
    leB (interiorOp gc b) b :=
  gc.counit b

-- Theorem 7: Monotonicity of interior
theorem interior_monotone (gc : GaloisConn A B leA leB)
    {b₁ b₂ : B} (h : leB b₁ b₂) : leB (interiorOp gc b₁) (interiorOp gc b₂) :=
  gc.lower_mono (gc.upper_mono h)

-- ============================================================================
-- Section 5: Idempotence Structure
-- ============================================================================

-- Theorem 8: Closure of closure is below closure
theorem closure_idempotent_le
    (gc : GaloisConn A B leA leB) (a : A) :
    leA (closureOp gc (closureOp gc a)) (closureOp gc a) :=
  gc.upper_mono (gc.counit (gc.lower a))

-- Theorem 9: Closure is below closure of closure (extensivity)
theorem closure_idempotent_ge
    (gc : GaloisConn A B leA leB) (a : A) :
    leA (closureOp gc a) (closureOp gc (closureOp gc a)) :=
  closure_extensive gc (closureOp gc a)

-- Theorem 10: Interior idempotent: int(int(b)) ≤ int(b)
theorem interior_idempotent_le
    (gc : GaloisConn A B leA leB) (b : B) :
    leB (interiorOp gc (interiorOp gc b)) (interiorOp gc b) :=
  interior_coextensive gc (interiorOp gc b)

-- Theorem 11: Interior idempotent: int(b) ≤ int(int(b))
theorem interior_idempotent_ge
    (gc : GaloisConn A B leA leB) (b : B) :
    leB (interiorOp gc b) (interiorOp gc (interiorOp gc b)) :=
  gc.lower_mono (gc.unit (gc.upper b))

-- ============================================================================
-- Section 6: Path Algebra for Closure/Interior
-- ============================================================================

-- Theorem 12: Double closure unfolds
noncomputable def double_closure_path (gc : GaloisConn A B leA leB) (a : A) :
    Path (closureOp gc (closureOp gc a))
         (gc.upper (gc.lower (gc.upper (gc.lower a)))) :=
  Path.refl _

-- Theorem 13: Double interior unfolds
noncomputable def double_interior_path (gc : GaloisConn A B leA leB) (b : B) :
    Path (interiorOp gc (interiorOp gc b))
         (gc.lower (gc.upper (gc.lower (gc.upper b)))) :=
  Path.refl _

-- Theorem 14: Closure then interior
noncomputable def closure_interior_path (gc : GaloisConn A B leA leB) (a : A) :
    Path (interiorOp gc (gc.lower a))
         (gc.lower (gc.upper (gc.lower a))) :=
  Path.refl _

-- Theorem 15: Interior then closure
noncomputable def interior_closure_path (gc : GaloisConn A B leA leB) (b : B) :
    Path (closureOp gc (gc.upper b))
         (gc.upper (gc.lower (gc.upper b))) :=
  Path.refl _

-- ============================================================================
-- Section 7: Composition of Galois Connections
-- ============================================================================

-- Theorem 16: Composition of Galois connections
noncomputable def composeGC
    (gc₁ : GaloisConn A B leA leB)
    (gc₂ : GaloisConn B C leB leC) :
    GaloisConn A C leA leC where
  lower := gc₂.lower ∘ gc₁.lower
  upper := gc₁.upper ∘ gc₂.upper
  unit a := gc₁.transA (gc₁.unit a) (gc₁.upper_mono (gc₂.unit (gc₁.lower a)))
  counit c := gc₂.transB (gc₂.lower_mono (gc₁.counit (gc₂.upper c))) (gc₂.counit c)
  lower_mono h := gc₂.lower_mono (gc₁.lower_mono h)
  upper_mono h := gc₁.upper_mono (gc₂.upper_mono h)
  transA := gc₁.transA
  transB := gc₂.transB

-- Theorem 17: Composed closure path
noncomputable def composed_closure_path
    (gc₁ : GaloisConn A B leA leB)
    (gc₂ : GaloisConn B C leB leC) (a : A) :
    Path (closureOp (composeGC gc₁ gc₂) a)
         (gc₁.upper (gc₂.upper (gc₂.lower (gc₁.lower a)))) :=
  Path.refl _

-- Theorem 18: Composed lower is composition path
noncomputable def composed_lower_path
    (gc₁ : GaloisConn A B leA leB)
    (gc₂ : GaloisConn B C leB leC) (a : A) :
    Path ((composeGC gc₁ gc₂).lower a) (gc₂.lower (gc₁.lower a)) :=
  Path.refl _

-- Theorem 19: Composed upper is composition path
noncomputable def composed_upper_path
    (gc₁ : GaloisConn A B leA leB)
    (gc₂ : GaloisConn B C leB leC) (c : C) :
    Path ((composeGC gc₁ gc₂).upper c) (gc₁.upper (gc₂.upper c)) :=
  Path.refl _

-- ============================================================================
-- Section 8: Closed Elements
-- ============================================================================

/-- An element is closed if applying the closure operator fixes it (up to order). -/
structure ClosedElement (gc : GaloisConn A B leA leB) where
  val : A
  closed_le : leA (closureOp gc val) val
  closed_ge : leA val (closureOp gc val)

-- Theorem 20: Image of upper is extensive (closed direction 1)
theorem upper_image_closed_ge (gc : GaloisConn A B leA leB) (b : B) :
    leA (gc.upper b) (closureOp gc (gc.upper b)) :=
  gc.unit (gc.upper b)

-- Theorem 21: Image of upper is retractive (closed direction 2)
theorem upper_image_closed_le (gc : GaloisConn A B leA leB) (b : B) :
    leA (closureOp gc (gc.upper b)) (gc.upper b) :=
  gc.upper_mono (gc.counit b)

-- Theorem 22: Build a ClosedElement from image of upper
noncomputable def closedFromUpper (gc : GaloisConn A B leA leB) (b : B) :
    ClosedElement gc where
  val := gc.upper b
  closed_le := upper_image_closed_le gc b
  closed_ge := upper_image_closed_ge gc b

-- Theorem 23: Closure of any element produces a closed element
noncomputable def closureIsClosed (gc : GaloisConn A B leA leB) (a : A) :
    ClosedElement gc where
  val := closureOp gc a
  closed_le := closure_idempotent_le gc a
  closed_ge := closure_idempotent_ge gc a

-- Theorem 24: Path witness for closureIsClosed val
noncomputable def closureIsClosed_val (gc : GaloisConn A B leA leB) (a : A) :
    Path (closureIsClosed gc a).val (closureOp gc a) :=
  Path.refl _

-- ============================================================================
-- Section 9: Open Elements (Dual)
-- ============================================================================

/-- An element is open (interior-closed) if applying interior fixes it. -/
structure OpenElement (gc : GaloisConn A B leA leB) where
  val : B
  open_le : leB (interiorOp gc val) val
  open_ge : leB val (interiorOp gc val)

-- Theorem 25: Image of lower gives open elements (co-ext)
theorem lower_image_open_le (gc : GaloisConn A B leA leB) (a : A) :
    leB (interiorOp gc (gc.lower a)) (gc.lower a) :=
  gc.counit (gc.lower a)

-- Theorem 26: Image of lower gives open elements (ext)
theorem lower_image_open_ge (gc : GaloisConn A B leA leB) (a : A) :
    leB (gc.lower a) (interiorOp gc (gc.lower a)) :=
  gc.lower_mono (gc.unit a)

-- Theorem 27: Build an OpenElement from image of lower
noncomputable def openFromLower (gc : GaloisConn A B leA leB) (a : A) :
    OpenElement gc where
  val := gc.lower a
  open_le := lower_image_open_le gc a
  open_ge := lower_image_open_ge gc a

-- Theorem 28: Interior of any element produces an open element
noncomputable def interiorIsOpen (gc : GaloisConn A B leA leB) (b : B) :
    OpenElement gc where
  val := interiorOp gc b
  open_le := interior_idempotent_le gc b
  open_ge := interior_idempotent_ge gc b

-- ============================================================================
-- Section 10: Abstract Closure Operator
-- ============================================================================

/-- A closure operator: extensive, monotone, idempotent. -/
structure ClosureOperator (A : Type u) (leA : A → A → Prop) where
  cl : A → A
  extensive : ∀ a, leA a (cl a)
  monotone  : ∀ {a b}, leA a b → leA (cl a) (cl b)
  idem_le   : ∀ a, leA (cl (cl a)) (cl a)
  idem_ge   : ∀ a, leA (cl a) (cl (cl a))

-- Theorem 29: Every Galois connection induces a closure operator
noncomputable def gcToClosureOp (gc : GaloisConn A B leA leB) :
    ClosureOperator A leA where
  cl := closureOp gc
  extensive := closure_extensive gc
  monotone := fun h => closure_monotone gc h
  idem_le := closure_idempotent_le gc
  idem_ge := closure_idempotent_ge gc

-- Theorem 30: Path witness: gcToClosureOp's cl is closureOp
noncomputable def gcToClosureOp_cl_path (gc : GaloisConn A B leA leB) :
    Path (gcToClosureOp gc).cl (closureOp gc) :=
  Path.refl _

-- ============================================================================
-- Section 11: Galois Insertion
-- ============================================================================

/-- A Galois insertion: lower composed with upper is identity up to Path. -/
structure GaloisInsertion (A : Type u) (B : Type v)
    (leA : A → A → Prop) (leB : B → B → Prop)
    extends GaloisConn A B leA leB where
  counit_eq : ∀ (b : B), Path (lower (upper b)) b

-- Theorem 31: In a Galois insertion, interior is identity (path witness)
noncomputable def insertion_interior_id
    (gi : GaloisInsertion A B leA leB) (b : B) :
    Path (interiorOp gi.toGaloisConn b) b :=
  gi.counit_eq b

-- Theorem 32: f . g . f = f in a Galois insertion
noncomputable def insertion_lower_upper_lower
    (gi : GaloisInsertion A B leA leB) (a : A) :
    Path (gi.lower (gi.upper (gi.lower a))) (gi.lower a) :=
  gi.counit_eq (gi.lower a)

-- Theorem 33: congrArg witness for insertion
noncomputable def insertion_congrArg
    (gi : GaloisInsertion A B leA leB) (f : B → C) (b : B) :
    Path (f (gi.lower (gi.upper b))) (f b) :=
  Path.congrArg f (gi.counit_eq b)

-- Theorem 34: Double interior in insertion is still identity
noncomputable def insertion_double_interior
    (gi : GaloisInsertion A B leA leB) (b : B) :
    Path (interiorOp gi.toGaloisConn (interiorOp gi.toGaloisConn b))
         b :=
  Path.trans (Path.congrArg (interiorOp gi.toGaloisConn) (gi.counit_eq b))
             (gi.counit_eq b)

-- ============================================================================
-- Section 12: Path Coherence for Adjunctions
-- ============================================================================

/-- Two Galois connections are equivalent if their components agree via paths. -/
structure GCEquiv (gc₁ gc₂ : GaloisConn A B leA leB) where
  lower_eq : ∀ a, Path (gc₁.lower a) (gc₂.lower a)
  upper_eq : ∀ b, Path (gc₁.upper b) (gc₂.upper b)

-- Theorem 35: GCEquiv is reflexive
noncomputable def GCEquiv.rfl (gc : GaloisConn A B leA leB) : GCEquiv gc gc where
  lower_eq _ := Path.refl _
  upper_eq _ := Path.refl _

-- Theorem 36: GCEquiv is symmetric
noncomputable def GCEquiv.symm' {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) : GCEquiv gc₂ gc₁ where
  lower_eq a := Path.symm (e.lower_eq a)
  upper_eq b := Path.symm (e.upper_eq b)

-- Theorem 37: GCEquiv is transitive
noncomputable def GCEquiv.trans'
    {gc₁ gc₂ gc₃ : GaloisConn A B leA leB}
    (e₁ : GCEquiv gc₁ gc₂) (e₂ : GCEquiv gc₂ gc₃) : GCEquiv gc₁ gc₃ where
  lower_eq a := Path.trans (e₁.lower_eq a) (e₂.lower_eq a)
  upper_eq b := Path.trans (e₁.upper_eq b) (e₂.upper_eq b)

-- Theorem 38: Closure operators from equivalent GCs agree
noncomputable def equiv_closure_path
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (a : A) :
    Path (closureOp gc₁ a) (closureOp gc₂ a) :=
  Path.trans (Path.congrArg gc₁.upper (e.lower_eq a))
    (e.upper_eq (gc₂.lower a))

-- ============================================================================
-- Section 13: Knaster-Tarski Fixed Point Structure
-- ============================================================================

/-- A fixed point of a closure operator. -/
structure FixedPoint (cl : ClosureOperator A leA) where
  val : A
  fixed_le : leA (cl.cl val) val
  fixed_ge : leA val (cl.cl val)

-- Theorem 39: Closure of a yields a fixed point
noncomputable def closureFixedPoint (cl : ClosureOperator A leA) (a : A) :
    FixedPoint cl where
  val := cl.cl a
  fixed_le := cl.idem_le a
  fixed_ge := cl.idem_ge a

-- Theorem 40: Path witness for the fixed point value
noncomputable def closureFixedPoint_val (cl : ClosureOperator A leA) (a : A) :
    Path (closureFixedPoint cl a).val (cl.cl a) :=
  Path.refl _

-- Theorem 41: A fixed point is below cl(b) whenever val ≤ b
theorem fixedPoint_below_closure
    (cl : ClosureOperator A leA)
    (trA : ∀ {a b c : A}, leA a b → leA b c → leA a c)
    (fp : FixedPoint cl) {b : A} (h : leA fp.val b) :
    leA fp.val (cl.cl b) :=
  trA fp.fixed_ge (cl.monotone h)

-- Theorem 42: Monotonicity of fixed point embedding
theorem fixedPoint_mono
    (cl : ClosureOperator A leA)
    (fp₁ fp₂ : FixedPoint cl) (h : leA fp₁.val fp₂.val) :
    leA fp₁.val fp₂.val :=
  h

/-! ### The theorem of Knaster and Tarski -/

/-- A complete lattice: a partial order with a bottom and a top element in which every set, given
as a predicate, has a least upper bound and a greatest lower bound. -/
structure CLat (L : Type u) where
  le : L → L → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  bot : L
  top : L
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  sup : (L → Prop) → L
  inf : (L → Prop) → L
  sup_upper : ∀ (S : L → Prop) a, S a → le a (sup S)
  sup_least : ∀ (S : L → Prop) u, (∀ a, S a → le a u) → le (sup S) u
  inf_lower : ∀ (S : L → Prop) a, S a → le (inf S) a
  inf_greatest : ∀ (S : L → Prop) l, (∀ a, S a → le l a) → le l (inf S)

/-- A monotone map of a complete lattice to itself. -/
structure MonoEndo {L : Type u} (K : CLat L) (f : L → L) : Prop where
  mono : ∀ a b, K.le a b → K.le (f a) (f b)

section FixedPoints

variable {L : Type u} (K : CLat L) (f : L → L)

/-- The pre-fixed points: `f x ≤ x`. -/
def preFP : L → Prop := fun x => K.le (f x) x

/-- The post-fixed points: `x ≤ f x`. -/
def postFP : L → Prop := fun x => K.le x (f x)

/-- The greatest lower bound of the pre-fixed points. -/
def lfp : L := K.inf (preFP K f)

/-- The least upper bound of the post-fixed points. -/
def gfp : L := K.sup (postFP K f)

/-- `lfp` lies below every pre-fixed point. -/
theorem lfp_le_of_preFP {x : L} (hx : K.le (f x) x) : K.le (lfp K f) x :=
  K.inf_lower (preFP K f) x hx

/-- `gfp` lies above every post-fixed point. -/
theorem le_gfp_of_postFP {x : L} (hx : K.le x (f x)) : K.le x (gfp K f) :=
  K.sup_upper (postFP K f) x hx

variable (hm : MonoEndo K f)
include hm

theorem kt_pre : K.le (f (lfp K f)) (lfp K f) :=
  K.inf_greatest (preFP K f) _ fun _ ha =>
    K.le_trans _ _ _ (hm.mono _ _ (lfp_le_of_preFP K f ha)) ha

theorem kt_post : K.le (lfp K f) (f (lfp K f)) :=
  lfp_le_of_preFP K f (hm.mono _ _ (kt_pre K f hm))

/-- Knaster and Tarski: `lfp` is a fixed point. By `lfp_le_of_preFP` it is the least one. -/
noncomputable def knaster_tarski : Path (f (lfp K f)) (lfp K f) :=
  Path.stepChain (K.le_antisymm _ _ (kt_pre K f hm) (kt_post K f hm))

theorem gfp_post : K.le (gfp K f) (f (gfp K f)) :=
  K.sup_least (postFP K f) _ fun _ ha =>
    K.le_trans _ _ _ ha (hm.mono _ _ (le_gfp_of_postFP K f ha))

theorem gfp_pre : K.le (f (gfp K f)) (gfp K f) :=
  le_gfp_of_postFP K f (hm.mono _ _ (gfp_post K f hm))

/-- `gfp` is a fixed point. By `le_gfp_of_postFP` it is the greatest one. -/
noncomputable def gfp_fixpoint : Path (f (gfp K f)) (gfp K f) :=
  Path.stepChain (K.le_antisymm _ _ (gfp_pre K f hm) (gfp_post K f hm))

theorem lfp_le_gfp : K.le (lfp K f) (gfp K f) :=
  le_gfp_of_postFP K f (kt_post K f hm)

omit hm in
/-- The iterates of `f` at the bottom element. -/
def kleeneIter : Nat → L
  | 0 => K.bot
  | n + 1 => f (kleeneIter n)

theorem kleene_ascending (n : Nat) : K.le (kleeneIter K f n) (kleeneIter K f (n + 1)) := by
  induction n with
  | zero => exact K.bot_le _
  | succ n ih => exact hm.mono _ _ ih

theorem kleene_below_lfp (n : Nat) : K.le (kleeneIter K f n) (lfp K f) := by
  induction n with
  | zero => exact K.bot_le _
  | succ n ih => exact K.le_trans _ _ _ (hm.mono _ _ ih) (kt_pre K f hm)

end FixedPoints

/-! ### An example with two fixed points -/

/-- The predicates on `Nat`, ordered by implication. -/
def natPredLattice : CLat (Nat → Prop) where
  le P Q := ∀ n, P n → Q n
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ n h := h₂ n (h₁ n h)
  le_antisymm _ _ h₁ h₂ := funext fun n => propext ⟨h₁ n, h₂ n⟩
  bot _ := False
  top _ := True
  bot_le _ _ h := h.elim
  le_top _ _ _ := trivial
  sup S n := ∃ P, S P ∧ P n
  inf S n := ∀ P, S P → P n
  sup_upper _ P hP _ h := ⟨P, hP, h⟩
  sup_least _ _ hu n := fun ⟨P, hP, h⟩ => hu P hP n h
  inf_lower _ P hP _ h := h P hP
  inf_greatest _ _ hl n h P hP := hl P hP n h

/-- Add `0` to a predicate. -/
def natStep (P : Nat → Prop) : Nat → Prop := fun n => n = 0 ∨ P n

theorem natStep_mono : MonoEndo natPredLattice natStep :=
  ⟨fun _ _ h n => Or.imp_right (h n)⟩

/-- The least fixed point of `natStep` holds at `0` only. -/
noncomputable def lfp_natStep : Path (lfp natPredLattice natStep) (fun n => n = 0) :=
  Path.stepChain (natPredLattice.le_antisymm _ _
    (lfp_le_of_preFP _ _ (fun _ h => h.elim id id))
    (natPredLattice.inf_greatest _ _ (fun _ hP n h => hP n (Or.inl h))))

/-- The greatest fixed point of `natStep` holds everywhere. -/
noncomputable def gfp_natStep : Path (gfp natPredLattice natStep) (fun _ => True) :=
  Path.stepChain (natPredLattice.le_antisymm _ _ (natPredLattice.le_top _)
    (le_gfp_of_postFP _ _ (fun _ _ => Or.inr trivial)))

theorem lfp_ne_gfp_natStep : lfp natPredLattice natStep ≠ gfp natPredLattice natStep := by
  intro h
  rw [lfp_natStep.toEq, gfp_natStep.toEq] at h
  exact Nat.one_ne_zero ((congrFun h 1).symm ▸ trivial)

-- ============================================================================
-- Section 14: Triangle Identities and Naturality
-- ============================================================================

-- Theorem 43: Unit naturality
theorem unit_naturality
    (gc : GaloisConn A B leA leB)
    {a₁ a₂ : A} (h : leA a₁ a₂) :
    leA a₁ (closureOp gc a₂) :=
  gc.transA h (gc.unit a₂)

-- Theorem 44: Counit naturality
theorem counit_naturality
    (gc : GaloisConn A B leA leB)
    {b₁ b₂ : B} (h : leB b₁ b₂) :
    leB (interiorOp gc b₁) b₂ :=
  gc.transB (gc.counit b₁) h

-- Theorem 45: Triangle identity: f(a) ≤ f(g(f(a)))
theorem triangle_lower
    (gc : GaloisConn A B leA leB) (a : A) :
    leB (gc.lower a) (interiorOp gc (gc.lower a)) :=
  gc.lower_mono (gc.unit a)

-- Theorem 46: Triangle identity: f(g(f(a))) ≤ f(a)
theorem triangle_lower_inv
    (gc : GaloisConn A B leA leB) (a : A) :
    leB (interiorOp gc (gc.lower a)) (gc.lower a) :=
  gc.counit (gc.lower a)

-- Theorem 47: Triangle identity: g(b) ≤ g(f(g(b)))
theorem triangle_upper
    (gc : GaloisConn A B leA leB) (b : B) :
    leA (gc.upper b) (closureOp gc (gc.upper b)) :=
  gc.unit (gc.upper b)

-- Theorem 48: Triangle identity: g(f(g(b))) ≤ g(b)
theorem triangle_upper_inv
    (gc : GaloisConn A B leA leB) (b : B) :
    leA (closureOp gc (gc.upper b)) (gc.upper b) :=
  gc.upper_mono (gc.counit b)

-- ============================================================================
-- Section 15: Paths Between Closure Operators
-- ============================================================================

/-- Two closure operators are path-equivalent if their actions agree. -/
structure ClosureEquiv (cl₁ cl₂ : ClosureOperator A leA) where
  cl_eq : ∀ a, Path (cl₁.cl a) (cl₂.cl a)

-- Theorem 49: ClosureEquiv is reflexive
noncomputable def ClosureEquiv.rfl (cl : ClosureOperator A leA) : ClosureEquiv cl cl where
  cl_eq _ := Path.refl _

-- Theorem 50: ClosureEquiv is symmetric
noncomputable def ClosureEquiv.symm'
    {cl₁ cl₂ : ClosureOperator A leA}
    (e : ClosureEquiv cl₁ cl₂) : ClosureEquiv cl₂ cl₁ where
  cl_eq a := Path.symm (e.cl_eq a)

-- Theorem 51: ClosureEquiv is transitive
noncomputable def ClosureEquiv.trans'
    {cl₁ cl₂ cl₃ : ClosureOperator A leA}
    (e₁ : ClosureEquiv cl₁ cl₂) (e₂ : ClosureEquiv cl₂ cl₃) :
    ClosureEquiv cl₁ cl₃ where
  cl_eq a := Path.trans (e₁.cl_eq a) (e₂.cl_eq a)

-- ============================================================================
-- Section 16: Product Order and Product Galois Connections
-- ============================================================================

/-- Product order on pairs. -/
noncomputable def prodLe {A : Type u} {B : Type v}
    (leA : A → A → Prop) (leB : B → B → Prop) : A × B → A × B → Prop :=
  fun p q => leA p.1 q.1 ∧ leB p.2 q.2

-- Theorem 52: Product of two Galois connections
noncomputable def productGC
    {A₁ : Type u} {B₁ : Type v} {A₂ : Type u} {B₂ : Type v}
    {leA₁ : A₁ → A₁ → Prop} {leB₁ : B₁ → B₁ → Prop}
    {leA₂ : A₂ → A₂ → Prop} {leB₂ : B₂ → B₂ → Prop}
    (gc₁ : GaloisConn A₁ B₁ leA₁ leB₁)
    (gc₂ : GaloisConn A₂ B₂ leA₂ leB₂) :
    GaloisConn (A₁ × A₂) (B₁ × B₂) (prodLe leA₁ leA₂) (prodLe leB₁ leB₂) where
  lower p := (gc₁.lower p.1, gc₂.lower p.2)
  upper q := (gc₁.upper q.1, gc₂.upper q.2)
  unit p := ⟨gc₁.unit p.1, gc₂.unit p.2⟩
  counit q := ⟨gc₁.counit q.1, gc₂.counit q.2⟩
  lower_mono h := ⟨gc₁.lower_mono h.1, gc₂.lower_mono h.2⟩
  upper_mono h := ⟨gc₁.upper_mono h.1, gc₂.upper_mono h.2⟩
  transA h₁ h₂ := ⟨gc₁.transA h₁.1 h₂.1, gc₂.transA h₁.2 h₂.2⟩
  transB h₁ h₂ := ⟨gc₁.transB h₁.1 h₂.1, gc₂.transB h₁.2 h₂.2⟩

-- Theorem 53: Product closure is component-wise
noncomputable def product_closure_path
    {A₁ : Type u} {B₁ : Type v} {A₂ : Type u} {B₂ : Type v}
    {leA₁ : A₁ → A₁ → Prop} {leB₁ : B₁ → B₁ → Prop}
    {leA₂ : A₂ → A₂ → Prop} {leB₂ : B₂ → B₂ → Prop}
    (gc₁ : GaloisConn A₁ B₁ leA₁ leB₁)
    (gc₂ : GaloisConn A₂ B₂ leA₂ leB₂)
    (p : A₁ × A₂) :
    Path (closureOp (productGC gc₁ gc₂) p)
         (closureOp gc₁ p.1, closureOp gc₂ p.2) :=
  Path.refl _

-- ============================================================================
-- Section 17: Identity Galois Connection
-- ============================================================================

-- Theorem 54: Identity Galois connection
noncomputable def idGC (reflA : ∀ a : A, leA a a)
    (trA : ∀ {a b c : A}, leA a b → leA b c → leA a c) :
    GaloisConn A A leA leA where
  lower := id
  upper := id
  unit a := reflA a
  counit a := reflA a
  lower_mono h := h
  upper_mono h := h
  transA := trA
  transB := trA

-- Theorem 55: Identity GC closure is identity (path)
noncomputable def idGC_closure_path
    (reflA : ∀ a : A, leA a a)
    (trA : ∀ {a b c : A}, leA a b → leA b c → leA a c)
    (a : A) :
    Path (closureOp (idGC reflA trA) a) a :=
  Path.refl _

-- ============================================================================
-- Section 18: Opposite/Dual Galois Connection
-- ============================================================================

-- Theorem 56: Opposite Galois connection (flip the adjunction)
noncomputable def opGC (gc : GaloisConn A B leA leB) :
    GaloisConn B A (fun b₁ b₂ => leB b₂ b₁) (fun a₁ a₂ => leA a₂ a₁) where
  lower := gc.upper
  upper := gc.lower
  unit b := gc.counit b
  counit a := gc.unit a
  lower_mono h := gc.upper_mono h
  upper_mono h := gc.lower_mono h
  transA h₁ h₂ := gc.transB h₂ h₁
  transB h₁ h₂ := gc.transA h₂ h₁

-- Theorem 57: Double opposite lower is original
noncomputable def opGC_involutive_lower (gc : GaloisConn A B leA leB) (a : A) :
    Path ((opGC (opGC gc)).lower a) (gc.lower a) :=
  Path.refl _

-- Theorem 58: Double opposite upper is original
noncomputable def opGC_involutive_upper (gc : GaloisConn A B leA leB) (b : B) :
    Path ((opGC (opGC gc)).upper b) (gc.upper b) :=
  Path.refl _

-- ============================================================================
-- Section 19: Transport and congrArg Coherence
-- ============================================================================

-- Theorem 59: Transport closure across GCEquiv
noncomputable def transport_closure
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (a : A) :
    Path (closureOp gc₁ a) (closureOp gc₂ a) :=
  equiv_closure_path e a

-- Theorem 60: Symmetry of transported closure
noncomputable def transport_closure_symm
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (a : A) :
    Path (closureOp gc₂ a) (closureOp gc₁ a) :=
  Path.symm (equiv_closure_path e a)

-- Theorem 61: congrArg through closure with equiv
noncomputable def equiv_closure_congrArg
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (f : A → C) (a : A) :
    Path (f (closureOp gc₁ a)) (f (closureOp gc₂ a)) :=
  Path.congrArg f (equiv_closure_path e a)

-- Theorem 62: congrArg for double closure
noncomputable def double_closure_congrArg
    (gc : GaloisConn A B leA leB) (f : A → C) (a : A) :
    Path (f (closureOp gc (closureOp gc a)))
         (f (gc.upper (gc.lower (gc.upper (gc.lower a))))) :=
  Path.refl _

-- ============================================================================
-- Section 20: GC Morphisms as a Groupoid
-- ============================================================================

/-- A morphism between Galois connections: components agree via paths. -/
structure GCMorphism
    (gc₁ : GaloisConn A B leA leB)
    (gc₂ : GaloisConn A B leA leB) where
  lower_path : ∀ a, Path (gc₁.lower a) (gc₂.lower a)
  upper_path : ∀ b, Path (gc₁.upper b) (gc₂.upper b)

-- Theorem 63: Identity morphism
noncomputable def GCMorphism.id (gc : GaloisConn A B leA leB) :
    GCMorphism gc gc where
  lower_path _ := Path.refl _
  upper_path _ := Path.refl _

-- Theorem 64: Composition of morphisms
noncomputable def GCMorphism.comp
    {gc₁ gc₂ gc₃ : GaloisConn A B leA leB}
    (m₁ : GCMorphism gc₁ gc₂) (m₂ : GCMorphism gc₂ gc₃) :
    GCMorphism gc₁ gc₃ where
  lower_path a := Path.trans (m₁.lower_path a) (m₂.lower_path a)
  upper_path b := Path.trans (m₁.upper_path b) (m₂.upper_path b)

-- Theorem 65: Inverse morphism
noncomputable def GCMorphism.inv
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (m : GCMorphism gc₁ gc₂) : GCMorphism gc₂ gc₁ where
  lower_path a := Path.symm (m.lower_path a)
  upper_path b := Path.symm (m.upper_path b)

-- Theorem 66: Morphism induces closure equiv
noncomputable def GCMorphism.toClosureEquiv
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (m : GCMorphism gc₁ gc₂) :
    ClosureEquiv (gcToClosureOp gc₁) (gcToClosureOp gc₂) where
  cl_eq a := equiv_closure_path ⟨m.lower_path, m.upper_path⟩ a

-- ============================================================================
-- Section 21: Path Algebra Coherence Lemmas
-- ============================================================================

-- Theorem 67: Trans of two closure paths
noncomputable def closure_path_trans
    {gc₁ gc₂ gc₃ : GaloisConn A B leA leB}
    (e₁ : GCEquiv gc₁ gc₂) (e₂ : GCEquiv gc₂ gc₃) (a : A) :
    Path (closureOp gc₁ a) (closureOp gc₃ a) :=
  Path.trans (equiv_closure_path e₁ a) (equiv_closure_path e₂ a)

-- Theorem 68: Symm involution on closure path
theorem closure_path_symm_symm
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (a : A) :
    Path.symm (Path.symm (equiv_closure_path e a)) = equiv_closure_path e a :=
  symm_symm (equiv_closure_path e a)

-- Theorem 69: Refl left identity
theorem closure_path_refl_left
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (a : A) :
    Path.trans (Path.refl _) (equiv_closure_path e a) = equiv_closure_path e a :=
  trans_refl_left (equiv_closure_path e a)

-- Theorem 70: Refl right identity
theorem closure_path_refl_right
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (a : A) :
    Path.trans (equiv_closure_path e a) (Path.refl _) = equiv_closure_path e a :=
  trans_refl_right (equiv_closure_path e a)

-- Theorem 71: symm distributes over trans for closure paths
theorem closure_symm_trans
    {gc₁ gc₂ gc₃ : GaloisConn A B leA leB}
    (e₁ : GCEquiv gc₁ gc₂) (e₂ : GCEquiv gc₂ gc₃) (a : A) :
    Path.symm (Path.trans (equiv_closure_path e₁ a) (equiv_closure_path e₂ a))
    = Path.trans (Path.symm (equiv_closure_path e₂ a))
                 (Path.symm (equiv_closure_path e₁ a)) :=
  symm_trans (equiv_closure_path e₁ a) (equiv_closure_path e₂ a)

-- Theorem 72: Path associativity for three GC equivs
theorem closure_path_assoc
    {gc₁ gc₂ gc₃ gc₄ : GaloisConn A B leA leB}
    (e₁ : GCEquiv gc₁ gc₂) (e₂ : GCEquiv gc₂ gc₃) (e₃ : GCEquiv gc₃ gc₄)
    (a : A) :
    Path.trans (Path.trans (equiv_closure_path e₁ a) (equiv_closure_path e₂ a))
               (equiv_closure_path e₃ a)
    = Path.trans (equiv_closure_path e₁ a)
                 (Path.trans (equiv_closure_path e₂ a) (equiv_closure_path e₃ a)) :=
  trans_assoc (equiv_closure_path e₁ a) (equiv_closure_path e₂ a)
              (equiv_closure_path e₃ a)

-- Theorem 73: congrArg preserves symm for GC paths
theorem gc_congrArg_symm
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (e : GCEquiv gc₁ gc₂) (f : A → C) (a : A) :
    Path.congrArg f (Path.symm (equiv_closure_path e a))
    = Path.symm (Path.congrArg f (equiv_closure_path e a)) :=
  congrArg_symm f (equiv_closure_path e a)

-- Theorem 74: congrArg preserves trans for GC paths
theorem gc_congrArg_trans
    {gc₁ gc₂ gc₃ : GaloisConn A B leA leB}
    (e₁ : GCEquiv gc₁ gc₂) (e₂ : GCEquiv gc₂ gc₃) (f : A → C) (a : A) :
    Path.congrArg f (Path.trans (equiv_closure_path e₁ a) (equiv_closure_path e₂ a))
    = Path.trans (Path.congrArg f (equiv_closure_path e₁ a))
                 (Path.congrArg f (equiv_closure_path e₂ a)) :=
  congrArg_trans f (equiv_closure_path e₁ a) (equiv_closure_path e₂ a)

-- ============================================================================
-- Section 22: Adjunction Characterization via Hom-sets
-- ============================================================================

/-- The adjunction property: f(a) ≤ b iff a ≤ g(b). -/
structure AdjunctionHom (A : Type u) (B : Type v)
    (leA : A → A → Prop) (leB : B → B → Prop)
    (f : A → B) (g : B → A) where
  left_adj  : ∀ {a : A} {b : B}, leB (f a) b → leA a (g b)
  right_adj : ∀ {a : A} {b : B}, leA a (g b) → leB (f a) b

-- Theorem 75: GaloisConn gives AdjunctionHom
theorem gcToAdjHom (gc : GaloisConn A B leA leB) :
    AdjunctionHom A B leA leB gc.lower gc.upper where
  left_adj h := gc.transA (gc.unit _) (gc.upper_mono h)
  right_adj h := gc.transB (gc.lower_mono h) (gc.counit _)

-- ============================================================================
-- Section 23: Further Closure Path Properties
-- ============================================================================

-- Theorem 76: Closure preserves ordering
theorem closure_preserves_leA
    (gc : GaloisConn A B leA leB) {a b : A}
    (h : leA a b) : leA (closureOp gc a) (closureOp gc b) :=
  closure_monotone gc h

-- Theorem 77: Applying a function to closure path via congrArg
noncomputable def closure_congrArg_func
    (gc : GaloisConn A B leA leB) (f : A → C) (a : A) :
    Path (f (closureOp gc a)) (f (gc.upper (gc.lower a))) :=
  Path.refl _

-- Theorem 78: Lower applied to closed element
theorem lower_of_closed
    (gc : GaloisConn A B leA leB) (ce : ClosedElement gc) :
    leB (gc.lower ce.val) (gc.lower (closureOp gc ce.val)) :=
  gc.lower_mono ce.closed_ge

-- Theorem 79: Upper applied to open element
theorem upper_of_open
    (gc : GaloisConn A B leA leB) (oe : OpenElement gc) :
    leA (gc.upper oe.val) (gc.upper (interiorOp gc oe.val)) :=
  gc.upper_mono oe.open_ge

-- Theorem 80: GC morphism comp with id left
theorem gc_morphism_comp_id_left
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (m : GCMorphism gc₁ gc₂) (a : A) :
    (GCMorphism.comp (GCMorphism.id gc₁) m).lower_path a
    = m.lower_path a := by
  unfold GCMorphism.comp GCMorphism.id
  simp

-- Theorem 81: GC morphism comp with id right
theorem gc_morphism_comp_id_right
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (m : GCMorphism gc₁ gc₂) (a : A) :
    (GCMorphism.comp m (GCMorphism.id gc₂)).lower_path a
    = m.lower_path a := by
  unfold GCMorphism.comp GCMorphism.id
  simp

-- Theorem 82: GC morphism inverse is involution
theorem gc_morphism_inv_inv
    {gc₁ gc₂ : GaloisConn A B leA leB}
    (m : GCMorphism gc₁ gc₂) (a : A) :
    (GCMorphism.inv (GCMorphism.inv m)).lower_path a
    = m.lower_path a := by
  unfold GCMorphism.inv
  exact symm_symm (m.lower_path a)

end ComputationalPaths.Path.Algebra.GaloisConnectionDeep
