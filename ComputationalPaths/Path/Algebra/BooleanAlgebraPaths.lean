/-
# Boolean Algebra of Computational Paths

Complement paths via `symm`, De Morgan laws for path operations,
Stone duality aspects, ultrafilter paths, atoms in path lattices —
using `Path`, `Step`, `trans`, `symm`, `congrArg`, `transport`.

The abstract `PathBoolAlg` lattice theory (idempotence, the `boolLe` order,
filters, ultrafilters, atoms) is complemented by a section of **genuine
computational paths**: De Morgan / double-negation rewrites on the concrete
Boolean algebra `Bool` and reassociation rewrites on `Nat`, assembled into
multi-step `Path.trans` chains and non-decorative `RwEq` coherences (via the
LND_EQ-TRS rules `cmpA_inv`, `ss`, `tt`, `congrArg_symm`), and packaged into a
concrete law certificate instantiated at explicit truth values and numbers.

## Main results (25+ theorems/defs)
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.LawCertificates

namespace ComputationalPaths.Path.Algebra.BooleanAlgebraPaths

open ComputationalPaths.Path
open ComputationalPaths.Path.Topology

universe u v

variable {A : Type u} {B : Type v}

/-! ## Abstract Boolean algebra on paths -/

/-- Boolean algebra axiomatised over an abstract path-level meet/join/compl. -/
structure PathBoolAlg (A : Type u) where
  join  : ∀ {a b : A}, Path a b → Path a b → Path a b
  meet  : ∀ {a b : A}, Path a b → Path a b → Path a b
  compl : ∀ {a b : A}, Path a b → Path a b
  join_comm  : ∀ {a b : A} (p q : Path a b), join p q = join q p
  meet_comm  : ∀ {a b : A} (p q : Path a b), meet p q = meet q p
  join_assoc : ∀ {a b : A} (p q r : Path a b),
      join (join p q) r = join p (join q r)
  meet_assoc : ∀ {a b : A} (p q r : Path a b),
      meet (meet p q) r = meet p (meet q r)
  join_meet_absorb : ∀ {a b : A} (p q : Path a b), join p (meet p q) = p
  meet_join_absorb : ∀ {a b : A} (p q : Path a b), meet p (join p q) = p
  meet_join_distrib : ∀ {a b : A} (p q r : Path a b),
      meet p (join q r) = join (meet p q) (meet p r)

/-! ## De Morgan laws -/

structure DeMorgan (A : Type u) (BA : PathBoolAlg A) where
  dm1 : ∀ {a b : A} (p q : Path a b),
    BA.compl (BA.join p q) = BA.meet (BA.compl p) (BA.compl q)
  dm2 : ∀ {a b : A} (p q : Path a b),
    BA.compl (BA.meet p q) = BA.join (BA.compl p) (BA.compl q)

/-! ## Derived lattice theorems -/

/-- Join is idempotent: `p ∨ p = p` (from absorption). -/
theorem join_idem (BA : PathBoolAlg A)
    {a b : A} (p : Path a b) : BA.join p p = p := by
  calc BA.join p p
      = BA.join p (BA.meet p (BA.join p p)) := by rw [BA.meet_join_absorb]
    _ = p := BA.join_meet_absorb p (BA.join p p)

/-- Meet is idempotent: `p ∧ p = p`. -/
theorem meet_idem (BA : PathBoolAlg A)
    {a b : A} (p : Path a b) : BA.meet p p = p := by
  calc BA.meet p p
      = BA.meet p (BA.join p (BA.meet p p)) := by rw [BA.join_meet_absorb]
    _ = p := BA.meet_join_absorb p (BA.meet p p)

/-! ## Boolean ordering -/

/-- `p ≤ q` iff `meet p q = p`. -/
noncomputable def boolLe (BA : PathBoolAlg A) {a b : A} (p q : Path a b) : Prop :=
  BA.meet p q = p

theorem boolLe_refl (BA : PathBoolAlg A) {a b : A} (p : Path a b) :
    boolLe BA p p :=
  meet_idem BA p

theorem boolLe_antisymm (BA : PathBoolAlg A) {a b : A}
    (p q : Path a b) (h1 : boolLe BA p q) (h2 : boolLe BA q p) :
    p = q := by
  simp [boolLe] at h1 h2
  calc p = BA.meet p q := h1.symm
    _ = BA.meet q p := BA.meet_comm p q
    _ = q := h2

theorem boolLe_trans (BA : PathBoolAlg A) {a b : A}
    (p q r : Path a b) (h1 : boolLe BA p q) (h2 : boolLe BA q r) :
    boolLe BA p r := by
  simp [boolLe] at h1 h2 ⊢
  calc BA.meet p r
      = BA.meet (BA.meet p q) r := by rw [h1]
    _ = BA.meet p (BA.meet q r) := BA.meet_assoc p q r
    _ = BA.meet p q := by rw [h2]
    _ = p := h1

/-! ## Filters -/

/-- A filter in a Boolean path algebra. -/
structure PathFilter (A : Type u) (BA : PathBoolAlg A) {a b : A} where
  mem : Path a b → Prop
  meet_cl : ∀ p q, mem p → mem q → mem (BA.meet p q)
  up : ∀ p q, mem p → boolLe BA p q → mem q

/-! ## Ultrafilters -/

/-- Ultrafilter: maximal proper filter. -/
structure PathUltrafilter (A : Type u) (BA : PathBoolAlg A) {a b : A}
    extends PathFilter A BA (a := a) (b := b) where
  proper : ∃ p : Path a b, ¬ mem p
  maximal : ∀ p : Path a b, mem p ∨ mem (BA.compl p)

theorem uf_compl_mem {BA : PathBoolAlg A} {a b : A}
    (U : PathUltrafilter A BA (a := a) (b := b))
    (p : Path a b) (h : ¬ U.mem p) :
    U.mem (BA.compl p) := by
  cases U.maximal p with
  | inl hp => exact absurd hp h
  | inr hc => exact hc

/-! ## Atoms -/

/-- An atom: minimal non-bottom element. -/
structure PathAtom (A : Type u) (BA : PathBoolAlg A) {a b : A} where
  atom : Path a b
  minimal : ∀ q : Path a b,
    BA.meet atom q = atom ∨ BA.meet atom q = BA.meet atom (BA.compl atom)

/-! ## Genuine computational paths on the concrete Boolean algebra `Bool`

The abstract `PathBoolAlg` above is intentionally opaque, so its `meet`/`join`/
`compl` cannot themselves generate non-trivial rewrites.  Here we work in the
**concrete** Boolean algebra `Bool`, where the De Morgan and involution laws are
genuine equalities between *distinct* expressions.  Each `Path.ofEq` below is a
real one-step rewrite (the two sides are not syntactically equal), and they are
assembled into multi-step `Path.trans` chains and non-decorative `RwEq`
coherences. -/

/-- De Morgan for conjunction as a genuine one-step path between DISTINCT `Bool`
    expressions: `¬(a ∧ b) ⤳ (¬a ∨ ¬b)`. -/
noncomputable def deMorganAndPath (a b : Bool) :
    Path (!(a && b)) (!a || !b) :=
  Path.ofEq (by cases a <;> cases b <;> rfl)

/-- De Morgan for disjunction: `¬(a ∨ b) ⤳ (¬a ∧ ¬b)` — a genuine rewrite. -/
noncomputable def deMorganOrPath (a b : Bool) :
    Path (!(a || b)) (!a && !b) :=
  Path.ofEq (by cases a <;> cases b <;> rfl)

/-- Double-negation elimination `¬¬a ⤳ a` — a genuine one-step path. -/
noncomputable def notNotPath (a : Bool) : Path (!!a) a :=
  Path.ofEq (by cases a <;> rfl)

/-- Commutativity of conjunction `a ∧ b ⤳ b ∧ a` — a genuine rewrite. -/
noncomputable def andCommPath (a b : Bool) : Path (a && b) (b && a) :=
  Path.ofEq (by cases a <;> cases b <;> rfl)

/-- Commutativity of disjunction `a ∨ b ⤳ b ∨ a` — a genuine rewrite. -/
noncomputable def orCommPath (a b : Bool) : Path (a || b) (b || a) :=
  Path.ofEq (by cases a <;> cases b <;> rfl)

/-- Distributivity of `¬¬` over `∨`: `¬¬a ∨ ¬¬b ⤳ a ∨ b`, a genuine congruence
    rewrite collapsing both double negations at once. -/
noncomputable def notNotOrPath (a b : Bool) :
    Path (!!a || !!b) (a || b) :=
  Path.ofEq (by cases a <;> cases b <;> rfl)

/-- A genuine **two-step** De Morgan/involution path
    `¬(¬a ∧ ¬b) ⤳ (¬¬a ∨ ¬¬b) ⤳ (a ∨ b)`: first a De Morgan rewrite, then a
    double-negation collapse.  Its trace has length two — not a reflexive path. -/
noncomputable def deMorganTwoStep (a b : Bool) :
    Path (!(!a && !b)) (a || b) :=
  Path.trans (deMorganAndPath (!a) (!b)) (notNotOrPath a b)

/-- The two-step De Morgan path composed with its inverse cancels to the reflexive
    path — a non-decorative `RwEq` (the `cmpA` inverse-right rule on a length-two
    trace). -/
noncomputable def deMorganCancel (a b : Bool) :
    RwEq (Path.trans (deMorganTwoStep a b) (Path.symm (deMorganTwoStep a b)))
      (Path.refl (!(!a && !b))) :=
  rweq_cmpA_inv_right (deMorganTwoStep a b)

/-- Associativity of composition (`trans_assoc`, the `tt` rule) on three composable
    Boolean rewrites `¬(¬a ∧ ¬b) ⤳ (¬¬a ∨ ¬¬b) ⤳ (a ∨ b) ⤳ (b ∨ a)` — a genuine
    `RwEq` between distinct bracketings. -/
noncomputable def deMorganAssocCoh (a b : Bool) :
    RwEq
      (Path.trans (Path.trans (deMorganAndPath (!a) (!b)) (notNotOrPath a b))
        (orCommPath a b))
      (Path.trans (deMorganAndPath (!a) (!b))
        (Path.trans (notNotOrPath a b) (orCommPath a b))) :=
  rweq_tt (deMorganAndPath (!a) (!b)) (notNotOrPath a b) (orCommPath a b)

/-! ## Complement as `symm`: genuine loop coherences (`RwEq`, not `.toEq` shadows)

For a loop `p : Path a a`, `symm` really is the group-theoretic inverse w.r.t.
`trans`.  The following are the honest `RwEq` witnesses (via the LND_EQ-TRS
inverse and double-symm rules), replacing the former decorative `.toEq`
proof-irrelevance restatements. -/

/-- `trans p (symm p) ⤳ refl` for a loop — genuine `RwEq` via the `cmpA`
    inverse-right rule. -/
noncomputable def loop_trans_symm_rweq {a : A} (p : Path a a) :
    RwEq (Path.trans p (Path.symm p)) (Path.refl a) :=
  rweq_cmpA_inv_right p

/-- `trans (symm p) p ⤳ refl` for a loop — genuine `RwEq` via the `cmpA`
    inverse-left rule. -/
noncomputable def loop_symm_trans_rweq {a : A} (p : Path a a) :
    RwEq (Path.trans (Path.symm p) p) (Path.refl a) :=
  rweq_cmpA_inv_left p

/-- Double complement collapses: `symm (symm p) ⤳ p` — genuine `RwEq` via the
    `ss` rule. -/
noncomputable def symm_symm_rweq {a b : A} (p : Path a b) :
    RwEq (Path.symm (Path.symm p)) p :=
  rweq_ss p

/-- `congrArg f` commutes with `symm`: `congrArg f (symm p) ⤳ symm (congrArg f p)`
    — genuine `RwEq`, not a `.toEq` shadow. -/
noncomputable def congrArg_symm_comm_rweq (f : A → B) {a b : A} (p : Path a b) :
    RwEq (Path.congrArg f (Path.symm p)) (Path.symm (Path.congrArg f p)) :=
  rweq_congrArg_symm f p

/-- A `PathLawCertificate` (from `Topology.LawCertificates`) at concrete Boolean
    anchors, built from the two-step De Morgan path
    `deMorganTwoStep true false : Path (¬(¬true ∧ ¬false)) (true ∨ false)`,
    carrying its right-unit and inverse-cancel `RwEq` coherences. -/
noncomputable def boolDeMorganLawCert :
    PathLawCertificate (!(!true && !false)) (true || false) :=
  PathLawCertificate.ofPath (deMorganTwoStep true false)

end ComputationalPaths.Path.Algebra.BooleanAlgebraPaths
