/-
# Model category structure on computational paths

This module introduces a model category interface for the weak category
of computational paths. We define weak equivalences, fibrations, and
cofibrations, with the axioms of Quillen: two-of-three, closure under
retracts, the two lifting axioms and the two factorization axioms.  Diagrams
commute up to `RwEq`.  Limits and colimits are not asked for: the weak category
of paths of a type rarely has them.

`RwEq` relates any two parallel paths (`QuotientPathInduction.rweqAny`), so every
diagram here commutes.  Hence the lifting axioms hold for all paths, and closure
under retracts forces each of the three classes to contain every path, whatever
the composition is (`ModelCategory.eq_trivial`).  Model structures with different
classes need another category: see `ModelCat` in
`ComputationalPaths.Path.Algebra.ModelCategoryDeep`.

## Key Results

- `ModelCategory`: a weak category equipped with weak equivalences, fibrations,
  cofibrations, and these axioms.
- `pathModelCategory`: the trivial model structure on computational paths.
- `ModelCategory.eq_trivial`: in every `ModelCategory` the three classes contain all paths.
- `factorization_functorial`: the two factorizations are functorial, with the chosen maps
  `cofTrivFibMap` and `trivCofFibMap` between the middle objects.

## References

- Quillen, *Homotopical Algebra*
- Hovey, *Model Categories*
-/

import ComputationalPaths.Path.Groupoid
import ComputationalPaths.Path.Rewrite.TraceCollapse

namespace ComputationalPaths
namespace Path

universe u

/-! ## Model category interface -/

namespace WeakCategory

variable {A : Type u}

/-- Two parallel paths are equal up to rewriting.  This holds for all parallel paths
(`eqv_any`), so a diagram stated with it always commutes. -/
def Eqv {a b : A} (p q : Path a b) : Prop := Nonempty (RwEq p q)

/-- Any two parallel paths are equal up to rewriting. -/
theorem eqv_any {a b : A} (p q : Path a b) : Eqv p q :=
  ⟨QuotientPathInduction.rweqAny p q⟩

/-- `f` is a retract of `g`: there are maps `s : a → c`, `r : c → a` and `s' : b → d`,
`r' : d → b` with `s r = 1` and `s' r' = 1`, and the squares `f s' = s g` and `g r' = r f`
commute.  By `eqv_any` only the four paths matter, so `f` is a retract of `g` as soon as there
are paths `a → c` and `b → d` (`isRetract_of_paths`). -/
def IsRetract (W : WeakCategory A) {a b c d : A} (f : Path a b) (g : Path c d) : Prop :=
  ∃ (s : Path a c) (r : Path c a) (s' : Path b d) (r' : Path d b),
    Eqv (W.comp s r) W.id ∧ Eqv (W.comp s' r') W.id ∧
      Eqv (W.comp f s') (W.comp s g) ∧ Eqv (W.comp g r') (W.comp r f)

/-- Paths between the ends make `f` a retract of `g`, for every composition. -/
theorem isRetract_of_paths (W : WeakCategory A) {a b c d : A} (f : Path a b) (g : Path c d)
    (s : Path a c) (s' : Path b d) : W.IsRetract f g :=
  ⟨s, Path.symm s, s', Path.symm s', eqv_any _ _, eqv_any _ _, eqv_any _ _, eqv_any _ _⟩

/-- `i` lifts against `p`: every commuting square `f p = i g` has a diagonal `h` with
`i h = f` and `h p = g`.  This holds for every `i` and `p` (`liftsAgainst_any`). -/
def LiftsAgainst (W : WeakCategory A) {a b c d : A} (i : Path a b) (p : Path c d) : Prop :=
  ∀ (f : Path a c) (g : Path b d), Eqv (W.comp f p) (W.comp i g) →
    ∃ h : Path b c, Eqv (W.comp i h) f ∧ Eqv (W.comp h p) g

/-- Every path lifts against every path, for every composition: `i⁻¹ f` has the right ends. -/
theorem liftsAgainst_any (W : WeakCategory A) {a b c d : A} (i : Path a b) (p : Path c d) :
    W.LiftsAgainst i p :=
  fun f _ _ => ⟨Path.trans (Path.symm i) f, eqv_any _ _, eqv_any _ _⟩

end WeakCategory

/-- A model category structure on the weak category of computational paths, with Quillen's axioms
stated up to `RwEq`.  Since `RwEq` relates all parallel paths, the lifting axioms are automatic
and the three classes contain every path (`ModelCategory.eq_trivial`): the only freedom left is
in the composition. -/
structure ModelCategory (A : Type u) extends WeakCategory A where
  /-- Weak equivalences. -/
  weq : {a b : A} → Path a b → Prop
  /-- Fibrations. -/
  fib : {a b : A} → Path a b → Prop
  /-- Cofibrations. -/
  cof : {a b : A} → Path a b → Prop
  /-- Two-of-three: the composite of weak equivalences. -/
  weq_comp : {a b c : A} → (f : Path a b) → (g : Path b c) → weq f → weq g → weq (comp f g)
  /-- Two-of-three: the second factor. -/
  weq_cancel_left :
    {a b c : A} → (f : Path a b) → (g : Path b c) → weq f → weq (comp f g) → weq g
  /-- Two-of-three: the first factor. -/
  weq_cancel_right :
    {a b c : A} → (f : Path a b) → (g : Path b c) → weq g → weq (comp f g) → weq f
  /-- Weak equivalences are closed under retracts. -/
  weq_retract : {a b c d : A} → (f : Path a b) → (g : Path c d) →
    toWeakCategory.IsRetract f g → weq g → weq f
  /-- Fibrations are closed under retracts. -/
  fib_retract : {a b c d : A} → (f : Path a b) → (g : Path c d) →
    toWeakCategory.IsRetract f g → fib g → fib f
  /-- Cofibrations are closed under retracts. -/
  cof_retract : {a b c d : A} → (f : Path a b) → (g : Path c d) →
    toWeakCategory.IsRetract f g → cof g → cof f
  /-- Cofibrations lift against trivial fibrations. -/
  cof_lifts : {a b c d : A} → (i : Path a b) → (p : Path c d) →
    cof i → fib p → weq p → toWeakCategory.LiftsAgainst i p
  /-- Trivial cofibrations lift against fibrations. -/
  triv_cof_lifts : {a b c d : A} → (i : Path a b) → (p : Path c d) →
    cof i → weq i → fib p → toWeakCategory.LiftsAgainst i p
  /-- Factorization as a cofibration followed by a trivial fibration. -/
  factorization_cof_triv_fib :
    {a b : A} → (p : Path a b) →
      ∃ (c : A) (i : Path a c) (q : Path c b),
        cof i ∧ fib q ∧ weq q ∧ Rw (comp i q) p
  /-- Factorization as a trivial cofibration followed by a fibration. -/
  factorization_triv_cof_fib :
    {a b : A} → (p : Path a b) →
      ∃ (c : A) (i : Path a c) (q : Path c b),
        cof i ∧ weq i ∧ fib q ∧ Rw (comp i q) p

namespace ModelCategory

variable {A : Type u}

/-- A trivial cofibration is both a cofibration and a weak equivalence. -/
noncomputable def trivialCofibration (M : ModelCategory A) {a b : A} (p : Path a b) : Prop :=
  M.cof p ∧ M.weq p

/-- A trivial fibration is both a fibration and a weak equivalence. -/
noncomputable def trivialFibration (M : ModelCategory A) {a b : A} (p : Path a b) : Prop :=
  M.fib p ∧ M.weq p

/-- Identities belong to all three classes: they are retracts of the maps in their
factorizations. -/
theorem id_mem (M : ModelCategory A) (a : A) :
    M.weq (M.id (a := a)) ∧ M.fib (M.id (a := a)) ∧ M.cof (M.id (a := a)) := by
  obtain ⟨c, i, q, hi, hq, hw, h⟩ := M.factorization_cof_triv_fib (M.id (a := a))
  have e : RwEq (M.comp i q) M.id := rweq_of_rw h
  have hid : WeakCategory.Eqv (M.comp (M.id (a := a)) M.id) M.id :=
    ⟨rweq_of_rw (M.left_id M.id)⟩
  have l : ∀ {b c : A} (p : Path b c), RwEq (M.comp M.id p) p := fun p => rweq_of_rw (M.left_id p)
  have hr : M.toWeakCategory.IsRetract (M.id (a := a)) q :=
    ⟨i, q, M.id, M.id, ⟨e⟩, hid, ⟨(l M.id).trans e.symm⟩,
      ⟨RwEq.refl _⟩⟩
  have hr' : M.toWeakCategory.IsRetract (M.id (a := a)) i :=
    ⟨M.id, M.id, i, q, hid, ⟨e⟩, ⟨RwEq.refl _⟩, ⟨e.trans (l M.id).symm⟩⟩
  exact ⟨M.weq_retract _ _ hr hw, M.fib_retract _ _ hr hq, M.cof_retract _ _ hr' hi⟩

/-- In every `ModelCategory`, whatever its composition, every path is a weak equivalence, a
fibration and a cofibration: it is a retract of an identity.  This is a collapse of the
definition, because all its diagrams commute up to `RwEq` (`WeakCategory.eqv_any`).  So the
classes of `pathModelCategory` are the only ones that satisfy the axioms. -/
theorem eq_trivial (M : ModelCategory A) {a b : A} (p : Path a b) :
    M.weq p ∧ M.fib p ∧ M.cof p := by
  have hr : M.toWeakCategory.IsRetract p (M.id (a := a)) :=
    M.toWeakCategory.isRetract_of_paths p M.id (Path.refl a) (Path.symm p)
  obtain ⟨h1, h2, h3⟩ := M.id_mem a
  exact ⟨M.weq_retract _ _ hr h1, M.fib_retract _ _ hr h2, M.cof_retract _ _ hr h3⟩

end ModelCategory

/-! ## Path model structure -/

section PathModel

variable (A : Type u)

/-- Weak equivalences in the path model structure: paths with rewrite inverses. -/
noncomputable def pathWeakEquivalence {a b : A} (p : Path a b) : Prop :=
  Nonempty (WeakCategory.IsIso (A := A) (WeakCategory.identity A) p)

/-- Fibrations in the path model structure (all paths). -/
noncomputable def pathFibration {a b : A} (_p : Path a b) : Prop :=
  a = a

/-- Cofibrations in the path model structure (all paths). -/
noncomputable def pathCofibration {a b : A} (_p : Path a b) : Prop :=
  a = a

/-- Every computational path is a weak equivalence. -/
theorem path_is_weak_equivalence {a b : A} (p : Path a b) :
    pathWeakEquivalence (A := A) p := by
  exact ⟨WeakGroupoid.isIso (A := A) (G := WeakGroupoid.identity A) p⟩

/-- Canonical path payload carrying explicit step-chain trace metadata. -/
structure PathEvidencePayload {a b : A} (p : Path a b) where
  /-- Canonical witness tied to the indexed endpoints and original path. -/
  canonical : Path a b
  /-- One-step/multi-step rewrite coherence from the canonical witness to `p`. -/
  canonical_rw : Rw canonical p
  canonical_rweq : RwEq canonical p
  /-- Explicit non-empty trace representative carrying the same toEq witness as `p`. -/
  traceRepresentative : Path a b
  trace_toEq : traceRepresentative.toEq = p.toEq
  trace_nonempty : traceRepresentative.steps ≠ []

/-- Build the canonical payload for any path using `Path.stepChain`. -/
noncomputable def canonicalPathEvidencePayload {a b : A} (p : Path a b) :
    PathEvidencePayload (A := A) p where
  canonical := p
  canonical_rw := Rw.refl p
  canonical_rweq := RwEq.refl p
  traceRepresentative := Path.stepChain p.toEq
  trace_toEq := rfl
  trace_nonempty := by
    simp [Path.stepChain]

/-- Enriched certificate that a path is a cofibration in the trivial model structure. -/
structure PathCofibrationCertificate {a b : A} (p : Path a b) where
  payload : PathEvidencePayload (A := A) p
  retract : Path b a
  retract_rw : Rw (Path.trans p retract) (Path.refl a)
  retract_rweq : RwEq (Path.trans p retract) (Path.refl a)
  cof_witness : pathCofibration (A := A) p

/-- Enriched certificate that a path is a fibration in the trivial model structure. -/
structure PathFibrationCertificate {a b : A} (p : Path a b) where
  payload : PathEvidencePayload (A := A) p
  sectionPath : Path b a
  section_rw : Rw (Path.trans sectionPath p) (Path.refl b)
  section_rweq : RwEq (Path.trans sectionPath p) (Path.refl b)
  fib_witness : pathFibration (A := A) p

/-- Canonical cofibration certificate with explicit cancellation and rewrite coherence. -/
noncomputable def canonical_path_cofibration_certificate {a b : A} (p : Path a b) :
    PathCofibrationCertificate (A := A) p where
  payload := canonicalPathEvidencePayload (A := A) p
  retract := Path.symm p
  retract_rw := rw_of_step (Step.trans_symm p)
  retract_rweq := rweq_of_step (Step.trans_symm p)
  cof_witness := rfl

/-- Canonical fibration certificate with explicit cancellation and rewrite coherence. -/
noncomputable def canonical_path_fibration_certificate {a b : A} (p : Path a b) :
    PathFibrationCertificate (A := A) p where
  payload := canonicalPathEvidencePayload (A := A) p
  sectionPath := Path.symm p
  section_rw := rw_of_step (Step.symm_trans p)
  section_rweq := rweq_of_step (Step.symm_trans p)
  fib_witness := rfl

/-- Every path lifts against every path: the diagonal of a square `f p = i g` is `i⁻¹ f`. -/
theorem path_liftsAgainst {a b c d : A} (i : Path a b) (p : Path c d) :
    (WeakCategory.identity A).LiftsAgainst i p := by
  rintro f g ⟨h⟩
  refine ⟨Path.trans (Path.symm i) f, ⟨rweq_of_step (Step.trans_cancel_left i f)⟩, ⟨?_⟩⟩
  exact (rweq_of_step (Step.trans_assoc (Path.symm i) f p)).trans
    ((rweq_trans_congr_right (Path.symm i) h).trans
      (rweq_of_step (Step.trans_cancel_right i g)))

/-- The trivial model category structure on computational paths. -/
noncomputable def pathModelCategory (A : Type u) : ModelCategory A where
  toWeakCategory := WeakCategory.identity A
  weq := fun {a b} p => pathWeakEquivalence (A := A) p
  fib := fun {a b} p => pathFibration (A := A) p
  cof := fun {a b} p => pathCofibration (A := A) p
  weq_comp := fun f g _ _ => path_is_weak_equivalence (A := A) (Path.trans f g)
  weq_cancel_left := fun _ g _ _ => path_is_weak_equivalence (A := A) g
  weq_cancel_right := fun f _ _ _ => path_is_weak_equivalence (A := A) f
  weq_retract := fun f _ _ _ => path_is_weak_equivalence (A := A) f
  fib_retract := fun _ _ _ _ => rfl
  cof_retract := fun _ _ _ _ => rfl
  cof_lifts := fun i p _ _ _ => path_liftsAgainst A i p
  triv_cof_lifts := fun i p _ _ _ => path_liftsAgainst A i p
  factorization_cof_triv_fib := by
    intro a b p
    refine ⟨b, p, Path.refl b, ?_, ?_, ?_, ?_⟩
    · exact rfl
    · exact rfl
    · exact path_is_weak_equivalence (A := A) (p := Path.refl b)
    · exact rw_of_step (Step.trans_refl_right p)
  factorization_triv_cof_fib := by
    intro a b p
    refine ⟨a, Path.refl a, p, ?_, ?_, ?_, ?_⟩
    · exact rfl
    · exact path_is_weak_equivalence (A := A) (p := Path.refl a)
    · exact rfl
    · exact rw_of_step (Step.trans_refl_left p)

/-- Step witness for the cofibration-trivial-fibration factorization rewrite. -/
def factorization_cof_triv_fib_step_witness {a b : A} (p : Path a b) :
    Step ((pathModelCategory A).comp p (Path.refl b)) p := by
  exact Step.trans_refl_right p

/-- Step witness for the trivial-cofibration-fibration factorization rewrite. -/
def factorization_triv_cof_fib_step_witness {a b : A} (p : Path a b) :
    Step ((pathModelCategory A).comp (Path.refl a) p) p := by
  exact Step.trans_refl_left p

/-- Step-level data for cofibration-trivial-fibration factorization. -/
theorem factorization_cof_triv_fib_step_factorization {a b : A} (p : Path a b) :
    ∃ (c : A) (i : Path a c) (q : Path c b),
      (pathModelCategory A).cof i ∧
      (pathModelCategory A).fib q ∧
      (pathModelCategory A).weq q ∧
      Nonempty (Step ((pathModelCategory A).comp i q) p) := by
  refine ⟨b, p, Path.refl b, rfl, rfl, ?_, ?_⟩
  · exact path_is_weak_equivalence (A := A) (p := Path.refl b)
  · exact ⟨factorization_cof_triv_fib_step_witness (A := A) p⟩

/-- Step-level data for trivial-cofibration-fibration factorization. -/
theorem factorization_triv_cof_fib_step_factorization {a b : A} (p : Path a b) :
    ∃ (c : A) (i : Path a c) (q : Path c b),
      (pathModelCategory A).cof i ∧
      (pathModelCategory A).weq i ∧
      (pathModelCategory A).fib q ∧
      Nonempty (Step ((pathModelCategory A).comp i q) p) := by
  refine ⟨a, Path.refl a, p, rfl, ?_, rfl, ?_⟩
  · exact path_is_weak_equivalence (A := A) (p := Path.refl a)
  · exact ⟨factorization_triv_cof_fib_step_witness (A := A) p⟩

/-- The cofibration-trivial-fibration factorization uses a trivial fibration. -/
theorem factorization_cof_triv_fib_trivial_fibration {a b : A} (p : Path a b) :
    ∃ (c : A) (i : Path a c) (q : Path c b),
      (pathModelCategory A).cof i ∧
      ModelCategory.trivialFibration (pathModelCategory A) q ∧
      Rw ((pathModelCategory A).comp i q) p := by
  rcases (pathModelCategory A).factorization_cof_triv_fib p with
    ⟨c, i, q, hcof, hfib, hweq, hrw⟩
  exact ⟨c, i, q, hcof, ⟨hfib, hweq⟩, hrw⟩

/-- The trivial-cofibration-fibration factorization uses a trivial cofibration. -/
theorem factorization_triv_cof_fib_trivial_cofibration {a b : A} (p : Path a b) :
    ∃ (c : A) (i : Path a c) (q : Path c b),
      ModelCategory.trivialCofibration (pathModelCategory A) i ∧
      (pathModelCategory A).fib q ∧
      Rw ((pathModelCategory A).comp i q) p := by
  rcases (pathModelCategory A).factorization_triv_cof_fib p with
    ⟨c, i, q, hcof, hweq, hfib, hrw⟩
  exact ⟨c, i, q, ⟨hcof, hweq⟩, hfib, hrw⟩

/-- Cofibration-trivial-fibration factorization gives an `Rw` rewrite from its Step witness. -/
theorem factorization_cof_triv_fib_rw_from_step {a b : A} (p : Path a b) :
    Rw ((pathModelCategory A).comp p (Path.refl b)) p := by
  exact rw_of_step (factorization_cof_triv_fib_step_witness (A := A) p)

/-- Trivial-cofibration-fibration factorization gives an `Rw` rewrite from its Step witness. -/
theorem factorization_triv_cof_fib_rw_from_step {a b : A} (p : Path a b) :
    Rw ((pathModelCategory A).comp (Path.refl a) p) p := by
  exact rw_of_step (factorization_triv_cof_fib_step_witness (A := A) p)

/-- Cofibration-trivial-fibration factorization gives an `RwEq` rewrite from its Step witness. -/
noncomputable def factorization_cof_triv_fib_rweq_from_step {a b : A} (p : Path a b) :
    RwEq ((pathModelCategory A).comp p (Path.refl b)) p := by
  exact rweq_of_step (factorization_cof_triv_fib_step_witness (A := A) p)

/-- Trivial-cofibration-fibration factorization gives an `RwEq` rewrite from its Step witness. -/
noncomputable def factorization_triv_cof_fib_rweq_from_step {a b : A} (p : Path a b) :
    RwEq ((pathModelCategory A).comp (Path.refl a) p) p := by
  exact rweq_of_step (factorization_triv_cof_fib_step_witness (A := A) p)

/-- Certificate for the cofibration/trivial-fibration factorization of a path. -/
structure CofTrivFibFactorizationCertificate {a b : A} (p : Path a b) where
  mid : A
  cofPart : Path a mid
  trivFibPart : Path mid b
  cof_witness : (pathModelCategory A).cof cofPart
  fib_witness : (pathModelCategory A).fib trivFibPart
  weq_witness : (pathModelCategory A).weq trivFibPart
  factor_rw : Rw ((pathModelCategory A).comp cofPart trivFibPart) p
  factor_rweq : RwEq ((pathModelCategory A).comp cofPart trivFibPart) p

/-- Certificate for the trivial-cofibration/fibration factorization of a path. -/
structure TrivCofFibFactorizationCertificate {a b : A} (p : Path a b) where
  mid : A
  trivCofPart : Path a mid
  fibPart : Path mid b
  cof_witness : (pathModelCategory A).cof trivCofPart
  weq_witness : (pathModelCategory A).weq trivCofPart
  fib_witness : (pathModelCategory A).fib fibPart
  factor_rw : Rw ((pathModelCategory A).comp trivCofPart fibPart) p
  factor_rweq : RwEq ((pathModelCategory A).comp trivCofPart fibPart) p

/-- Enriched cofibration/trivial-fibration factorization data with typed certificates. -/
structure CofTrivFibFactorizationCertificateWithCoherence {a b : A} (p : Path a b) where
  base : CofTrivFibFactorizationCertificate (A := A) p
  cof_certificate : PathCofibrationCertificate (A := A) base.cofPart
  triv_fib_certificate : PathFibrationCertificate (A := A) base.trivFibPart

/-- Enriched trivial-cofibration/fibration factorization data with typed certificates. -/
structure TrivCofFibFactorizationCertificateWithCoherence {a b : A} (p : Path a b) where
  base : TrivCofFibFactorizationCertificate (A := A) p
  triv_cof_certificate : PathCofibrationCertificate (A := A) base.trivCofPart
  fib_certificate : PathFibrationCertificate (A := A) base.fibPart

/-- The canonical cofibration/trivial-fibration factorization with explicit rewrite evidence. -/
noncomputable def cof_triv_fib_factorization_certificate {a b : A} (p : Path a b) :
    CofTrivFibFactorizationCertificate (A := A) p where
  mid := b
  cofPart := p
  trivFibPart := Path.refl b
  cof_witness := rfl
  fib_witness := rfl
  weq_witness := path_is_weak_equivalence (A := A) (p := Path.refl b)
  factor_rw := factorization_cof_triv_fib_rw_from_step (A := A) p
  factor_rweq := factorization_cof_triv_fib_rweq_from_step (A := A) p

/-- The canonical trivial-cofibration/fibration factorization with explicit rewrite evidence. -/
noncomputable def triv_cof_fib_factorization_certificate {a b : A} (p : Path a b) :
    TrivCofFibFactorizationCertificate (A := A) p where
  mid := a
  trivCofPart := Path.refl a
  fibPart := p
  cof_witness := rfl
  weq_witness := path_is_weak_equivalence (A := A) (p := Path.refl a)
  fib_witness := rfl
  factor_rw := factorization_triv_cof_fib_rw_from_step (A := A) p
  factor_rweq := factorization_triv_cof_fib_rweq_from_step (A := A) p

/-- Accessor preserving the original factorization API inside enriched data. -/
@[simp] noncomputable def CofTrivFibFactorizationCertificateWithCoherence.toBase
    {a b : A} {p : Path a b}
    (cert : CofTrivFibFactorizationCertificateWithCoherence (A := A) p) :
    CofTrivFibFactorizationCertificate (A := A) p :=
  cert.base

/-- Accessor preserving the original factorization API inside enriched data. -/
@[simp] noncomputable def TrivCofFibFactorizationCertificateWithCoherence.toBase
    {a b : A} {p : Path a b}
    (cert : TrivCofFibFactorizationCertificateWithCoherence (A := A) p) :
    TrivCofFibFactorizationCertificate (A := A) p :=
  cert.base

/-- Build enriched cofibration/trivial-fibration factorization data. -/
noncomputable def cof_triv_fib_factorization_certificate_with_coherence {a b : A}
    (p : Path a b) :
    CofTrivFibFactorizationCertificateWithCoherence (A := A) p := by
  let base := cof_triv_fib_factorization_certificate (A := A) p
  exact
    { base := base
      cof_certificate := canonical_path_cofibration_certificate (A := A) base.cofPart
      triv_fib_certificate := canonical_path_fibration_certificate (A := A) base.trivFibPart }

/-- Build enriched trivial-cofibration/fibration factorization data. -/
noncomputable def triv_cof_fib_factorization_certificate_with_coherence {a b : A}
    (p : Path a b) :
    TrivCofFibFactorizationCertificateWithCoherence (A := A) p := by
  let base := triv_cof_fib_factorization_certificate (A := A) p
  exact
    { base := base
      triv_cof_certificate := canonical_path_cofibration_certificate (A := A) base.trivCofPart
      fib_certificate := canonical_path_fibration_certificate (A := A) base.fibPart }

/-- Step-level factorization can be packaged with a trivial fibration witness. -/
theorem factorization_cof_triv_fib_step_trivial_fibration {a b : A} (p : Path a b) :
    ∃ (c : A) (i : Path a c) (q : Path c b),
      (pathModelCategory A).cof i ∧
      ModelCategory.trivialFibration (pathModelCategory A) q ∧
      Nonempty (Step ((pathModelCategory A).comp i q) p) := by
  refine ⟨b, p, Path.refl b, rfl, ?_, ?_⟩
  · exact ⟨rfl, path_is_weak_equivalence (A := A) (p := Path.refl b)⟩
  · exact ⟨factorization_cof_triv_fib_step_witness (A := A) p⟩

/-- Step-level factorization can be packaged with a trivial cofibration witness. -/
theorem factorization_triv_cof_fib_step_trivial_cofibration {a b : A} (p : Path a b) :
    ∃ (c : A) (i : Path a c) (q : Path c b),
      ModelCategory.trivialCofibration (pathModelCategory A) i ∧
      (pathModelCategory A).fib q ∧
      Nonempty (Step ((pathModelCategory A).comp i q) p) := by
  refine ⟨a, Path.refl a, p, ?_, rfl, ?_⟩
  · exact ⟨rfl, path_is_weak_equivalence (A := A) (p := Path.refl a)⟩
  · exact ⟨factorization_triv_cof_fib_step_witness (A := A) p⟩

/-- Weak equivalences satisfy two-of-three in the path model structure. -/
theorem weq_two_of_three {a b c : A} (f : Path a b) (g : Path b c) :
    ((pathModelCategory A).weq f ∧ (pathModelCategory A).weq g →
      (pathModelCategory A).weq ((pathModelCategory A).comp f g)) ∧
    ((pathModelCategory A).weq f ∧
      (pathModelCategory A).weq ((pathModelCategory A).comp f g) →
      (pathModelCategory A).weq g) ∧
    ((pathModelCategory A).weq g ∧
      (pathModelCategory A).weq ((pathModelCategory A).comp f g) →
      (pathModelCategory A).weq f) := by
  refine ⟨?_, ?_⟩
  · intro _h
    refine ⟨?_⟩
    refine
      { inv := Path.trans (Path.symm g) (Path.symm f)
        left_inv := ?_
        right_inv := ?_ }
    · change Rw
        (Path.trans (Path.trans (Path.symm g) (Path.symm f)) (Path.trans f g))
        (Path.refl c)
      have h1 :
          Rw
            (Path.trans (Path.trans (Path.symm g) (Path.symm f)) (Path.trans f g))
            (Path.trans (Path.symm g) (Path.trans (Path.symm f) (Path.trans f g))) :=
        rw_of_step (Step.trans_assoc (Path.symm g) (Path.symm f) (Path.trans f g))
      have h2 :
          Rw
            (Path.trans (Path.symm g) (Path.trans (Path.symm f) (Path.trans f g)))
            (Path.trans (Path.symm g) g) :=
        rw_of_step
          (Step.trans_congr_right (Path.symm g) (Step.trans_cancel_right f g))
      have h3 : Rw (Path.trans (Path.symm g) g) (Path.refl c) :=
        rw_of_step (Step.symm_trans g)
      exact rw_trans (rw_trans h1 h2) h3
    · change Rw
        (Path.trans (Path.trans f g) (Path.trans (Path.symm g) (Path.symm f)))
        (Path.refl a)
      have h1 :
          Rw
            (Path.trans (Path.trans f g) (Path.trans (Path.symm g) (Path.symm f)))
            (Path.trans f (Path.trans g (Path.trans (Path.symm g) (Path.symm f)))) :=
        rw_of_step (Step.trans_assoc f g (Path.trans (Path.symm g) (Path.symm f)))
      have h2 :
          Rw
            (Path.trans f (Path.trans g (Path.trans (Path.symm g) (Path.symm f))))
            (Path.trans f (Path.symm f)) :=
        rw_of_step
          (Step.trans_congr_right f (Step.trans_cancel_left g (Path.symm f)))
      have h3 : Rw (Path.trans f (Path.symm f)) (Path.refl a) :=
        rw_of_step (Step.trans_symm f)
      exact rw_trans (rw_trans h1 h2) h3
  · refine ⟨?_, ?_⟩
    · intro _h
      exact path_is_weak_equivalence (A := A) (p := g)
    · intro _h
      exact path_is_weak_equivalence (A := A) (p := f)

/-- The first two-of-three implication: compositions of weak equivalences are weak equivalences. -/
theorem weq_two_of_three_comp {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq f →
    (pathModelCategory A).weq g →
    (pathModelCategory A).weq ((pathModelCategory A).comp f g) := by
  intro hf hg
  exact (weq_two_of_three (A := A) f g).1 ⟨hf, hg⟩

/-- The second two-of-three implication: canceling a weak equivalence on the left. -/
theorem weq_two_of_three_cancel_left {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq f →
    (pathModelCategory A).weq ((pathModelCategory A).comp f g) →
    (pathModelCategory A).weq g := by
  intro hf hfg
  exact (weq_two_of_three (A := A) f g).2.1 ⟨hf, hfg⟩

/-- The third two-of-three implication: canceling a weak equivalence on the right. -/
theorem weq_two_of_three_cancel_right {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq g →
    (pathModelCategory A).weq ((pathModelCategory A).comp f g) →
    (pathModelCategory A).weq f := by
  intro hg hfg
  exact (weq_two_of_three (A := A) f g).2.2 ⟨hg, hfg⟩

/-- If a composite is a weak equivalence, each factor is weakly equivalent in the path model. -/
theorem weq_two_of_three_from_composite {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq ((pathModelCategory A).comp f g) →
    (pathModelCategory A).weq f ∧ (pathModelCategory A).weq g := by
  intro hfg
  have hf₀ : (pathModelCategory A).weq f :=
    path_is_weak_equivalence (A := A) (p := f)
  have hg : (pathModelCategory A).weq g :=
    weq_two_of_three_cancel_left (A := A) f g hf₀ hfg
  have hf : (pathModelCategory A).weq f :=
    weq_two_of_three_cancel_right (A := A) f g hg hfg
  exact ⟨hf, hg⟩

/-- Two-of-three packaged as an iff with the composite. -/
theorem weq_comp_iff_factors_weq {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq ((pathModelCategory A).comp f g) ↔
      ((pathModelCategory A).weq f ∧ (pathModelCategory A).weq g) := by
  constructor
  · intro hfg
    exact weq_two_of_three_from_composite (A := A) f g hfg
  · intro hfg
    exact weq_two_of_three_comp (A := A) f g hfg.1 hfg.2

/-- Two-of-three as an iff once the left factor is fixed as a weak equivalence. -/
theorem weq_two_of_three_iff_of_left {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq f →
    ((pathModelCategory A).weq g ↔
      (pathModelCategory A).weq ((pathModelCategory A).comp f g)) := by
  intro hf
  constructor
  · intro hg
    exact weq_two_of_three_comp (A := A) f g hf hg
  · intro hfg
    exact weq_two_of_three_cancel_left (A := A) f g hf hfg

/-- Two-of-three as an iff once the right factor is fixed as a weak equivalence. -/
theorem weq_two_of_three_iff_of_right {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq g →
    ((pathModelCategory A).weq f ↔
      (pathModelCategory A).weq ((pathModelCategory A).comp f g)) := by
  intro hg
  constructor
  · intro hf
    exact weq_two_of_three_comp (A := A) f g hf hg
  · intro hfg
    exact weq_two_of_three_cancel_right (A := A) f g hg hfg

/-- Identities are weak equivalences in the path model structure. -/
theorem weq_refl (a : A) :
    (pathModelCategory A).weq (Path.refl a) := by
  refine ⟨?_⟩
  refine
    { inv := Path.refl a
      left_inv := rw_of_step (Step.trans_refl_left (Path.refl a))
      right_inv := rw_of_step (Step.trans_refl_right (Path.refl a)) }

/-- Weak equivalences are closed under path inversion. -/
theorem weq_symm {a b : A} {p : Path a b} :
    (pathModelCategory A).weq p →
    (pathModelCategory A).weq (Path.symm p) := by
  intro _hp
  refine ⟨?_⟩
  refine
    { inv := p
      left_inv := rw_of_step (Step.trans_symm p)
      right_inv := rw_of_step (Step.symm_trans p) }

/-- A diagonal lifting certificate records a filler `h` of the square with sides `f`, `g`, `i`
and `p`, and its two triangles `i h = f` and `h p = g`. -/
structure LiftingCertificate {a b c d : A}
    (f : Path a c) (g : Path b d) (i : Path a b) (p : Path c d) where
  filler : Path b c
  left_triangle : Rw (Path.trans i filler) f
  left_triangle_rweq : RwEq (Path.trans i filler) f
  right_triangle_rweq : RwEq (Path.trans filler p) g
  filler_weq : (pathModelCategory A).weq filler

/-- A square with a filler commutes. -/
noncomputable def LiftingCertificate.square {a b c d : A}
    {f : Path a c} {g : Path b d} {i : Path a b} {p : Path c d}
    (cert : LiftingCertificate (A := A) f g i p) : RwEq (Path.trans f p) (Path.trans i g) :=
  (rweq_trans_congr_left p cert.left_triangle_rweq).symm.trans
    ((rweq_of_step (Step.trans_assoc i cert.filler p)).trans
      (rweq_trans_congr_right i cert.right_triangle_rweq))

/-- The canonical filler `i⁻¹ ; f` of a commuting square, with both triangles. -/
noncomputable def canonical_lifting_certificate {a b c d : A}
    (f : Path a c) (g : Path b d) (i : Path a b) (p : Path c d)
    (square : RwEq (Path.trans f p) (Path.trans i g)) :
    LiftingCertificate (A := A) f g i p where
  filler := Path.trans (Path.symm i) f
  left_triangle := rw_of_step (Step.trans_cancel_left i f)
  left_triangle_rweq := rweq_of_step (Step.trans_cancel_left i f)
  right_triangle_rweq := (rweq_of_step (Step.trans_assoc (Path.symm i) f p)).trans
    ((rweq_trans_congr_right (Path.symm i) square).trans
      (rweq_of_step (Step.trans_cancel_right i g)))
  filler_weq := path_is_weak_equivalence (A := A) (Path.trans (Path.symm i) f)

/-- Cofibrations are closed under composition in the path model structure. -/
theorem cofibration_comp {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).cof f →
    (pathModelCategory A).cof g →
    (pathModelCategory A).cof ((pathModelCategory A).comp f g) := by
  intro _ _
  exact rfl

/-- Fibrations are closed under composition in the path model structure. -/
theorem fibration_comp {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).fib f →
    (pathModelCategory A).fib g →
    (pathModelCategory A).fib ((pathModelCategory A).comp f g) := by
  intro _ _
  exact rfl

/-- Trivial cofibrations have LLP against fibrations (all paths lift). -/
theorem lifting_property {a b c d : A}
    (f : Path a c) (g : Path b d) (i : Path a b) (p : Path c d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    RwEq (Path.trans f p) (Path.trans i g) →
    ∃ cert : LiftingCertificate (A := A) f g i p,
      cert.filler = Path.trans (Path.symm i) f := by
  intro _ _ square
  exact ⟨canonical_lifting_certificate (A := A) f g i p square, rfl⟩

/-- A commuting square has a diagonal filler path, together with its two triangles. -/
theorem lifting_property_nonempty {a b c d : A}
    (f : Path a c) (g : Path b d) (i : Path a b) (p : Path c d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    RwEq (Path.trans f p) (Path.trans i g) →
    Nonempty (LiftingCertificate (A := A) f g i p) := by
  intro hi hp hsquare
  rcases lifting_property (A := A) f g i p hi hp hsquare with ⟨cert, _⟩
  exact ⟨cert⟩

/-- The canonical diagonal filler and its two triangles. -/
theorem lifting_property_explicit_filler {a b c d : A}
    (f : Path a c) (g : Path b d) (i : Path a b) (p : Path c d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    RwEq (Path.trans f p) (Path.trans i g) →
    Rw (Path.trans i (Path.trans (Path.symm i) f)) f ∧
      Nonempty (RwEq (Path.trans (Path.trans (Path.symm i) f) p) g) := by
  intro _ _ square
  exact ⟨(canonical_lifting_certificate (A := A) f g i p square).left_triangle,
    ⟨(canonical_lifting_certificate (A := A) f g i p square).right_triangle_rweq⟩⟩

/-- Left lifting property: trivial cofibrations lift against all fibrations. -/
theorem left_lifting_property {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (g : Path b d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    RwEq (Path.trans f p) (Path.trans i g) →
    ∃ cert : LiftingCertificate (A := A) f g i p,
      cert.filler = Path.trans (Path.symm i) f :=
  lifting_property (A := A) f g i p

/-- Right lifting property: cofibrations lift against trivial fibrations. -/
theorem right_lifting_property {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (g : Path b d) :
    (pathModelCategory A).cof i →
    ModelCategory.trivialFibration (pathModelCategory A) p →
    RwEq (Path.trans f p) (Path.trans i g) →
    ∃ cert : LiftingCertificate (A := A) f g i p,
      cert.filler = Path.trans (Path.symm i) f := by
  intro _ _ square
  exact ⟨canonical_lifting_certificate (A := A) f g i p square, rfl⟩

/-- Left lifting property yields a nonempty type of diagonal fillers. -/
theorem left_lifting_property_nonempty {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (g : Path b d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    RwEq (Path.trans f p) (Path.trans i g) →
    Nonempty (LiftingCertificate (A := A) f g i p) :=
  lifting_property_nonempty (A := A) f g i p

/-- Right lifting property yields a nonempty type of diagonal fillers. -/
theorem right_lifting_property_nonempty {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (g : Path b d) :
    (pathModelCategory A).cof i →
    ModelCategory.trivialFibration (pathModelCategory A) p →
    RwEq (Path.trans f p) (Path.trans i g) →
    Nonempty (LiftingCertificate (A := A) f g i p) := by
  intro _ _ square
  exact ⟨canonical_lifting_certificate (A := A) f g i p square⟩

/-- Canonical filler chosen by the left lifting construction, with its two triangles. -/
theorem left_lifting_property_canonical_filler {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (g : Path b d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    RwEq (Path.trans f p) (Path.trans i g) →
    Rw (Path.trans i (Path.trans (Path.symm i) f)) f ∧
      Nonempty (RwEq (Path.trans (Path.trans (Path.symm i) f) p) g) :=
  lifting_property_explicit_filler (A := A) f g i p

/-- Canonical filler chosen by the right lifting construction, with its two triangles. -/
theorem right_lifting_property_canonical_filler {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (g : Path b d) :
    (pathModelCategory A).cof i →
    ModelCategory.trivialFibration (pathModelCategory A) p →
    RwEq (Path.trans f p) (Path.trans i g) →
    Rw (Path.trans i (Path.trans (Path.symm i) f)) f ∧
      Nonempty (RwEq (Path.trans (Path.trans (Path.symm i) f) p) g) := by
  intro _ _ square
  exact ⟨(canonical_lifting_certificate (A := A) f g i p square).left_triangle,
    ⟨(canonical_lifting_certificate (A := A) f g i p square).right_triangle_rweq⟩⟩

/-- The canonical filler of the left lifting property is a weak equivalence. -/
theorem left_lifting_property_filler_weq {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (_g : Path b d) :
    ModelCategory.trivialCofibration (pathModelCategory A) i →
    (pathModelCategory A).fib p →
    (pathModelCategory A).weq (Path.trans (Path.symm i) f) := by
  intro _ _
  exact path_is_weak_equivalence (A := A) (p := Path.trans (Path.symm i) f)

/-- The canonical filler of the right lifting property is a weak equivalence. -/
theorem right_lifting_property_filler_weq {a b c d : A}
    (i : Path a b) (p : Path c d) (f : Path a c) (_g : Path b d) :
    (pathModelCategory A).cof i →
    ModelCategory.trivialFibration (pathModelCategory A) p →
    (pathModelCategory A).weq (Path.trans (Path.symm i) f) := by
  intro _ _
  exact path_is_weak_equivalence (A := A) (p := Path.trans (Path.symm i) f)

/-- Weak equivalences compose. -/
theorem weq_comp {a b c : A} (f : Path a b) (g : Path b c) :
    (pathModelCategory A).weq f →
    (pathModelCategory A).weq g →
    (pathModelCategory A).weq ((pathModelCategory A).comp f g) := by
  intro _ _
  exact path_is_weak_equivalence (A := A) (Path.trans f g)

/-- Trivial cofibrations compose. -/
theorem trivial_cofibration_comp {a b c : A} (f : Path a b) (g : Path b c) :
    ModelCategory.trivialCofibration (pathModelCategory A) f →
    ModelCategory.trivialCofibration (pathModelCategory A) g →
    ModelCategory.trivialCofibration (pathModelCategory A)
      ((pathModelCategory A).comp f g) := by
  intro ⟨hcf, hwf⟩ ⟨hcg, hwg⟩
  exact ⟨rfl, path_is_weak_equivalence (A := A) (Path.trans f g)⟩

/-- Trivial fibrations compose. -/
theorem trivial_fibration_comp {a b c : A} (f : Path a b) (g : Path b c) :
    ModelCategory.trivialFibration (pathModelCategory A) f →
    ModelCategory.trivialFibration (pathModelCategory A) g →
    ModelCategory.trivialFibration (pathModelCategory A)
      ((pathModelCategory A).comp f g) := by
  intro ⟨hff, hwf⟩ ⟨hfg, hwg⟩
  exact ⟨rfl, path_is_weak_equivalence (A := A) (Path.trans f g)⟩

/-- Identity paths are trivial cofibrations. -/
theorem refl_is_trivial_cofibration (a : A) :
    ModelCategory.trivialCofibration (pathModelCategory A) (Path.refl a) :=
  ⟨rfl, weq_refl A a⟩

/-- Identity paths are trivial fibrations. -/
theorem refl_is_trivial_fibration (a : A) :
    ModelCategory.trivialFibration (pathModelCategory A) (Path.refl a) :=
  ⟨rfl, weq_refl A a⟩

/-- Retracts of weak equivalences are weak equivalences in the path model structure. -/
theorem retract_weq {a b c d : A}
    (f : Path a b) (g : Path c d)
    (s : Path a c) (r : Path c a) (s' : Path b d) (r' : Path d b)
    (_hs : Rw (Path.trans s r) (Path.refl a))
    (_hs' : Rw (Path.trans s' r') (Path.refl b)) :
    (pathModelCategory A).weq g →
    (pathModelCategory A).weq f := by
  intro _hg
  exact path_is_weak_equivalence (A := A) (p := f)

/-- The map between the middle objects of the cofibration/trivial-fibration factorizations of `f`
and `g` that belongs to a square with sides `u` and `v`.  The middle objects are the targets of
`f` and `g`, and the map is `v`. -/
noncomputable def cofTrivFibMap {a b a' b' : A} (f : Path a b) (g : Path a' b')
    (_u : Path a a') (v : Path b b') :
    Path (cof_triv_fib_factorization_certificate A f).mid
      (cof_triv_fib_factorization_certificate A g).mid := v

/-- The map between the middle objects of the trivial-cofibration/fibration factorizations of `f`
and `g` that belongs to a square with sides `u` and `v`.  The middle objects are the sources of
`f` and `g`, and the map is `u`. -/
noncomputable def trivCofFibMap {a b a' b' : A} (f : Path a b) (g : Path a' b')
    (u : Path a a') (_v : Path b b') :
    Path (triv_cof_fib_factorization_certificate A f).mid
      (triv_cof_fib_factorization_certificate A g).mid := u

/-- The canonical factorizations are functorial.  The maps `cofTrivFibMap` and `trivCofFibMap`
send the identity square to the identity and the composite of two squares to the composite, as
equations of paths with their traces.  For a square `u g = f v` they commute with both factors,
up to `RwEq`; the derivations use only the unit steps and the given square, but the existence of
such derivations is no condition, since `RwEq` relates all parallel paths. -/
theorem factorization_functorial {a b a' b' : A}
    (f : Path a b) (g : Path a' b') (u : Path a a') (v : Path b b')
    (square : RwEq (Path.trans u g) (Path.trans f v)) :
    (cofTrivFibMap A f f (Path.refl a) (Path.refl b) = Path.refl _ ∧
      trivCofFibMap A f f (Path.refl a) (Path.refl b) = Path.refl _) ∧
    (∀ {a'' b'' : A} (h : Path a'' b'') (u' : Path a' a'') (v' : Path b' b''),
      cofTrivFibMap A f h (Path.trans u u') (Path.trans v v') =
          Path.trans (cofTrivFibMap A f g u v) (cofTrivFibMap A g h u' v') ∧
        trivCofFibMap A f h (Path.trans u u') (Path.trans v v') =
          Path.trans (trivCofFibMap A f g u v) (trivCofFibMap A g h u' v')) ∧
    (Nonempty (RwEq
        (Path.trans (cof_triv_fib_factorization_certificate A f).cofPart (cofTrivFibMap A f g u v))
        (Path.trans u (cof_triv_fib_factorization_certificate A g).cofPart)) ∧
      Nonempty (RwEq (Path.trans (cof_triv_fib_factorization_certificate A f).trivFibPart v)
        (Path.trans (cofTrivFibMap A f g u v)
          (cof_triv_fib_factorization_certificate A g).trivFibPart))) ∧
    Nonempty (RwEq
        (Path.trans (triv_cof_fib_factorization_certificate A f).trivCofPart
          (trivCofFibMap A f g u v))
        (Path.trans u (triv_cof_fib_factorization_certificate A g).trivCofPart)) ∧
      Nonempty (RwEq (Path.trans (triv_cof_fib_factorization_certificate A f).fibPart v)
        (Path.trans (trivCofFibMap A f g u v)
          (triv_cof_fib_factorization_certificate A g).fibPart)) :=
  ⟨⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
    ⟨⟨square.symm⟩,
      ⟨(rweq_of_step (Step.trans_refl_left v)).trans
        (rweq_of_step (Step.trans_refl_right v)).symm⟩⟩,
    ⟨(rweq_of_step (Step.trans_refl_left u)).trans
      (rweq_of_step (Step.trans_refl_right u)).symm⟩, ⟨square.symm⟩⟩

/-- Factorizations of `f`, `g` and `f · g` whose composites agree. -/
theorem factorization_comp {a b c : A}
    (f : Path a b) (g : Path b c) :
    ∃ (i₁ : Path a b) (p₁ : Path b b)
      (i₂ : Path b c) (p₂ : Path c c)
      (i₁₂ : Path a b) (p₁₂ : Path b c),
      (pathModelCategory A).cof i₁ ∧ (pathModelCategory A).fib p₁ ∧
      (pathModelCategory A).cof i₂ ∧ (pathModelCategory A).fib p₂ ∧
      (pathModelCategory A).cof i₁₂ ∧ (pathModelCategory A).fib p₁₂ ∧
      Rw ((pathModelCategory A).comp i₁ p₁) f ∧
      Rw ((pathModelCategory A).comp i₂ p₂) g ∧
      Rw ((pathModelCategory A).comp i₁₂ p₁₂) ((pathModelCategory A).comp f g) ∧
      Rw ((pathModelCategory A).comp ((pathModelCategory A).comp i₁ p₁)
            ((pathModelCategory A).comp i₂ p₂))
         ((pathModelCategory A).comp i₁₂ p₁₂) := by
  refine ⟨f, Path.refl b, g, Path.refl c, f, Path.trans g (Path.refl c), ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact rw_of_step (Step.trans_refl_right f)
  · exact rw_of_step (Step.trans_refl_right g)
  · exact rw_of_step (Step.trans_congr_right f (Step.trans_refl_right g))
  · change
      Rw (Path.trans (Path.trans f (Path.refl b)) (Path.trans g (Path.refl c)))
        (Path.trans f (Path.trans g (Path.refl c)))
    have h1 :
        Rw (Path.trans (Path.trans f (Path.refl b)) (Path.trans g (Path.refl c)))
          (Path.trans f (Path.trans (Path.refl b) (Path.trans g (Path.refl c)))) :=
      rw_of_step (Step.trans_assoc f (Path.refl b) (Path.trans g (Path.refl c)))
    have h2 :
        Rw (Path.trans f (Path.trans (Path.refl b) (Path.trans g (Path.refl c))))
          (Path.trans f (Path.trans g (Path.refl c))) :=
      rw_of_step (Step.trans_congr_right f (Step.trans_refl_left (Path.trans g (Path.refl c))))
    exact rw_trans h1 h2

end PathModel

/-! ## Summary -/

/-!
We introduced a model category interface for computational paths and
constructed the trivial model structure where every path is a fibration,
cofibration, and weak equivalence, with factorization via reflexive paths.

Properties of the trivial structure, with explicit proofs:
- `weq_two_of_three`: two-of-three property with explicit Step-based proof
- `weq_refl`: identity is a weak equivalence
- `weq_symm`: weak equivalences closed under inversion
- `cofibration_comp`, `fibration_comp`: closure under composition
- `lifting_property`: commuting squares have diagonal lifts, with both triangles
- `retract_weq`: retracts of weak equivalences are weak equivalences
- `factorization_functorial`: the chosen maps between the middle objects respect identities and
  composites of squares

The lifts and the commuting diagrams here exist for all paths with the right ends, because
`RwEq` relates all parallel paths.
-/

end Path
end ComputationalPaths
