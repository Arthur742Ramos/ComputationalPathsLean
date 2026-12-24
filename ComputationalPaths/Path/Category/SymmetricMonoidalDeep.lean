/-
# Monoidal structures on a type, with paths compared by their steps

The objects here are the elements of a type, and the associators, unitors and
braidings are paths between them. Two paths are equal only when their recorded
steps agree. These are not monoidal categories; for those see
`ComputationalPaths/Path/OmegaGroupoid/CoherencePathsDeep.lean`.

Results:
* `maclane_iff_no_steps`: all parallel canonical paths are equal exactly when
  canonical paths record no steps.
* `coherent_of_traceFree`: it is enough that the structure paths record none;
  lists under concatenation and `Nat` under addition are instances.
* `not_coherent_of_unitor_step`: a unitor with a step breaks coherence.
* A braiding with a two-sided inverse records no steps, and in a symmetric
  structure `braid b a = braidInv a b`.
* Lax and strong monoidal functors, with the identity as an example.
-/

import ComputationalPaths.Path.Basic

/-!
# Monoidal data on a type and coherence of its structure paths

`MonoidalData` is a tensor on the elements of a type with associator and unitor
paths.  `maclane_iff_no_steps` shows that all parallel `CanonicalPath`s are equal
exactly when canonical paths record no steps, and `coherent_of_traceFree` gives a
sufficient condition, used for `listMonoidal` and `natMonoidal`.  A `BraidingData`
with its inverse laws forces `braid` to record no steps (`BraidingData.braid_steps`).
-/

namespace ComputationalPaths

open Path

universe u

namespace SymmetricMonoidalDeep

variable {A : Type u}

-- ============================================================================
-- §1  Monoidal Structure on Paths
-- ============================================================================

/-- A monoidal structure on a type: a tensor operation with unit, where
    associator and unitors are paths connecting the rearranged expressions. -/
structure MonoidalData (A : Type u) where
  tensor : A → A → A
  unit : A
  assoc : (a b c : A) → Path (tensor (tensor a b) c) (tensor a (tensor b c))
  assocInv : (a b c : A) → Path (tensor a (tensor b c)) (tensor (tensor a b) c)
  leftUnitor : (a : A) → Path (tensor unit a) a
  leftUnitorInv : (a : A) → Path a (tensor unit a)
  rightUnitor : (a : A) → Path (tensor a unit) a
  rightUnitorInv : (a : A) → Path a (tensor a unit)

variable {M : MonoidalData A}

notation:70 a " ⊗ₘ " b => MonoidalData.tensor _ a b

/-- Tensor two paths: first in the left argument, then in the right. -/
noncomputable def tensorPath (M : MonoidalData A) {a b c d : A}
    (p : Path a b) (q : Path c d) :
    Path (M.tensor a c) (M.tensor b d) :=
  Path.trans (Path.congrArg (M.tensor · c) p) (Path.congrArg (M.tensor b ·) q)

-- tensorPath with refl on both sides is refl
theorem tensorPath_refl_refl (M : MonoidalData A) (a b : A) :
    tensorPath M (Path.refl a) (Path.refl b) = Path.refl (M.tensor a b) := by
  simp [tensorPath]

-- tensorPath with refl on right
theorem tensorPath_refl_right (M : MonoidalData A) {a b : A}
    (p : Path a b) (c : A) :
    tensorPath M p (Path.refl c) = Path.congrArg (M.tensor · c) p := by
  simp [tensorPath]

-- tensorPath with refl on left
theorem tensorPath_refl_left (M : MonoidalData A) (a : A) {c d : A}
    (q : Path c d) :
    tensorPath M (Path.refl a) q = Path.congrArg (M.tensor a ·) q := by
  simp [tensorPath]

-- ============================================================================
-- §2  Pentagon Axiom
-- ============================================================================

/-- Left path around the pentagon: two associators. -/
noncomputable def pentagonLeft (M : MonoidalData A) (a b c d : A) :
    Path (M.tensor (M.tensor (M.tensor a b) c) d)
         (M.tensor a (M.tensor b (M.tensor c d))) :=
  Path.trans (M.assoc (M.tensor a b) c d) (M.assoc a b (M.tensor c d))

/-- Right path around the pentagon: associator on first factor, then
    associator in context, then associator on second factor. -/
noncomputable def pentagonRight (M : MonoidalData A) (a b c d : A) :
    Path (M.tensor (M.tensor (M.tensor a b) c) d)
         (M.tensor a (M.tensor b (M.tensor c d))) :=
  Path.trans
    (Path.congrArg (M.tensor · d) (M.assoc a b c))
    (Path.trans (M.assoc a (M.tensor b c) d)
      (Path.congrArg (M.tensor a ·) (M.assoc b c d)))

/-- Pentagon coherence: the two paths around the pentagon are equal. -/
structure PentagonAxiom (M : MonoidalData A) where
  pentagon : (a b c d : A) → pentagonLeft M a b c d = pentagonRight M a b c d

-- ============================================================================
-- §3  Triangle Axiom
-- ============================================================================

/-- Left side of the triangle: right unitor tensored with identity. -/
noncomputable def triangleLeft (M : MonoidalData A) (a b : A) :
    Path (M.tensor (M.tensor a M.unit) b) (M.tensor a b) :=
  Path.congrArg (M.tensor · b) (M.rightUnitor a)

/-- Right side: associator then left unitor. -/
noncomputable def triangleRight (M : MonoidalData A) (a b : A) :
    Path (M.tensor (M.tensor a M.unit) b) (M.tensor a b) :=
  Path.trans (M.assoc a M.unit b) (Path.congrArg (M.tensor a ·) (M.leftUnitor b))

/-- Triangle coherence: the two sides are equal. -/
structure TriangleAxiom (M : MonoidalData A) where
  triangle : (a b : A) → triangleLeft M a b = triangleRight M a b

-- ============================================================================
-- §4  Coherence Theorem Structure
-- ============================================================================

/-- Full monoidal coherence: pentagon + triangle. -/
structure MonoidalCoherence (M : MonoidalData A) extends
    PentagonAxiom M, TriangleAxiom M

/-- The canonical paths of `M`: those built from the structure paths by
composition and by tensoring with an object. -/
inductive CanonicalPath (M : MonoidalData A) : {a b : A} → Path a b → Prop
  | refl (a : A) : CanonicalPath M (Path.refl a)
  | assoc (a b c : A) : CanonicalPath M (M.assoc a b c)
  | assocInv (a b c : A) : CanonicalPath M (M.assocInv a b c)
  | leftUnitor (a : A) : CanonicalPath M (M.leftUnitor a)
  | leftUnitorInv (a : A) : CanonicalPath M (M.leftUnitorInv a)
  | rightUnitor (a : A) : CanonicalPath M (M.rightUnitor a)
  | rightUnitorInv (a : A) : CanonicalPath M (M.rightUnitorInv a)
  | trans {a b c : A} {p : Path a b} {q : Path b c} :
      CanonicalPath M p → CanonicalPath M q → CanonicalPath M (Path.trans p q)
  | tensorLeft (c : A) {a b : A} {p : Path a b} :
      CanonicalPath M p → CanonicalPath M (Path.congrArg (M.tensor c ·) p)
  | tensorRight (c : A) {a b : A} {p : Path a b} :
      CanonicalPath M p → CanonicalPath M (Path.congrArg (M.tensor · c) p)

/-- Every canonical path has a canonical path back. -/
theorem CanonicalPath.exists_back {M : MonoidalData A} {a b : A} {p : Path a b}
    (h : CanonicalPath M p) : ∃ q : Path b a, CanonicalPath M q := by
  induction h with
  | refl a => exact ⟨_, .refl a⟩
  | assoc a b c => exact ⟨_, .assocInv a b c⟩
  | assocInv a b c => exact ⟨_, .assoc a b c⟩
  | leftUnitor a => exact ⟨_, .leftUnitorInv a⟩
  | leftUnitorInv a => exact ⟨_, .leftUnitor a⟩
  | rightUnitor a => exact ⟨_, .rightUnitorInv a⟩
  | rightUnitorInv a => exact ⟨_, .rightUnitor a⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .trans h₂ h₁⟩
  | tensorLeft c _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .tensorLeft c h⟩
  | tensorRight c _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .tensorRight c h⟩

/-- Mac Lane coherence: any two parallel canonical paths are equal.  The paths
have to be canonical, because arbitrary parallel paths can differ in their traces. -/
structure MacLaneCoherence (M : MonoidalData A) : Prop where
  coherent : ∀ {a b : A} (p q : Path a b),
    CanonicalPath M p → CanonicalPath M q → p = q

/-- Coherence holds for raw paths exactly when canonical paths record no steps:
a canonical path followed by one back has to be the reflexive path. -/
theorem maclane_iff_no_steps (M : MonoidalData A) :
    MacLaneCoherence M ↔
      ∀ {a b : A} (p : Path a b), CanonicalPath M p → p.steps = [] := by
  constructor
  · intro C a b p hp
    obtain ⟨q, hq⟩ := hp.exists_back
    exact ((Path.length_eq_zero_iff p).mp (by
      have h := _root_.congrArg Path.length
        (C.coherent _ _ (.trans hp hq) (.refl a))
      rw [Path.length_trans, Path.length_refl] at h
      omega))
  · intro h
    exact ⟨fun p q hp hq => (Path.ext_steps p q).mpr ((h p hp).trans (h q hq).symm)⟩

/-- The structure paths of `M` record no steps. -/
structure TraceFree (M : MonoidalData A) : Prop where
  assoc : ∀ a b c : A, (M.assoc a b c).steps = []
  assocInv : ∀ a b c : A, (M.assocInv a b c).steps = []
  leftUnitor : ∀ a : A, (M.leftUnitor a).steps = []
  leftUnitorInv : ∀ a : A, (M.leftUnitorInv a).steps = []
  rightUnitor : ∀ a : A, (M.rightUnitor a).steps = []
  rightUnitorInv : ∀ a : A, (M.rightUnitorInv a).steps = []

/-- A structure whose structure paths record no steps satisfies Mac Lane
coherence. -/
theorem coherent_of_traceFree {M : MonoidalData A} (h : TraceFree M) :
    MacLaneCoherence M := by
  refine (maclane_iff_no_steps _).mpr fun p hp => ?_
  induction hp with
  | refl => rfl
  | assoc a b c => exact h.assoc a b c
  | assocInv a b c => exact h.assocInv a b c
  | leftUnitor a => exact h.leftUnitor a
  | leftUnitorInv a => exact h.leftUnitorInv a
  | rightUnitor a => exact h.rightUnitor a
  | rightUnitorInv a => exact h.rightUnitorInv a
  | trans _ _ h₁ h₂ => simp [Path.trans, h₁, h₂]
  | tensorLeft _ _ ih => simp [Path.congrArg, ih]
  | tensorRight _ _ ih => simp [Path.congrArg, ih]

/-- Lists under concatenation, with structure paths that record no steps. -/
def listMonoidal (X : Type u) : MonoidalData (List X) where
  tensor := (· ++ ·)
  unit := []
  assoc := fun a b c => Path.mk [] (List.append_assoc a b c)
  assocInv := fun a b c => Path.mk [] (List.append_assoc a b c).symm
  leftUnitor := fun a => Path.mk [] (List.nil_append a)
  leftUnitorInv := fun a => Path.mk [] (List.nil_append a).symm
  rightUnitor := fun a => Path.mk [] (List.append_nil a)
  rightUnitorInv := fun a => Path.mk [] (List.append_nil a).symm


/-- Lists satisfy Mac Lane coherence. -/
theorem listMonoidal_coherent (X : Type u) : MacLaneCoherence (listMonoidal X) :=
  coherent_of_traceFree
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩

/-- A left unitor that records a step breaks coherence. -/
theorem not_coherent_of_unitor_step (M : MonoidalData A) (a : A)
    (h : (M.leftUnitor a).steps ≠ []) : ¬ MacLaneCoherence M :=
  fun C => h ((maclane_iff_no_steps M).mp C _ (.leftUnitor a))

-- ============================================================================
-- §5  Braided Structure
-- ============================================================================

/-- A braiding: paths `a ⊗ b → b ⊗ a` with two-sided inverses. Since `braidIso`
says that two composed traces are empty, `braid` can record no steps
(`BraidingData.braid_steps`). -/
structure BraidingData (M : MonoidalData A) where
  braid : (a b : A) → Path (M.tensor a b) (M.tensor b a)
  braidInv : (a b : A) → Path (M.tensor b a) (M.tensor a b)
  braidIso : (a b : A) → Path.trans (braid a b) (braidInv a b) = Path.refl (M.tensor a b)
  braidIsoInv : (a b : A) → Path.trans (braidInv a b) (braid a b) = Path.refl (M.tensor b a)

/-- A braiding records no steps. -/
theorem BraidingData.braid_steps {M : MonoidalData A} (B : BraidingData M) (a b : A) :
    (B.braid a b).steps = [] := by
  have h := _root_.congrArg Path.steps (B.braidIso a b)
  exact (List.append_eq_nil_iff.mp h).1

/-- Neither does its inverse. -/
theorem BraidingData.braidInv_steps {M : MonoidalData A} (B : BraidingData M) (a b : A) :
    (B.braidInv a b).steps = [] := by
  have h := _root_.congrArg Path.steps (B.braidIso a b)
  exact (List.append_eq_nil_iff.mp h).2

-- ============================================================================
-- §6  Hexagon Axioms
-- ============================================================================

/-- Left path of first hexagon:
    (a⊗b)⊗c →[α] a⊗(b⊗c) →[σ] (b⊗c)⊗a →[α] b⊗(c⊗a) -/
noncomputable def hexLeftI (M : MonoidalData A) (B : BraidingData M) (a b c : A) :
    Path (M.tensor (M.tensor a b) c) (M.tensor b (M.tensor c a)) :=
  Path.trans (M.assoc a b c)
    (Path.trans (B.braid a (M.tensor b c))
      (M.assoc b c a))

/-- Right path of first hexagon:
    (a⊗b)⊗c →[σ⊗id] (b⊗a)⊗c →[α] b⊗(a⊗c) →[id⊗σ] b⊗(c⊗a) -/
noncomputable def hexRightI (M : MonoidalData A) (B : BraidingData M) (a b c : A) :
    Path (M.tensor (M.tensor a b) c) (M.tensor b (M.tensor c a)) :=
  Path.trans (Path.congrArg (M.tensor · c) (B.braid a b))
    (Path.trans (M.assoc b a c)
      (Path.congrArg (M.tensor b ·) (B.braid a c)))

/-- Left path of second hexagon:
    a⊗(b⊗c) →[α⁻¹] (a⊗b)⊗c →[σ] c⊗(a⊗b) →[α⁻¹] (c⊗a)⊗b -/
noncomputable def hexLeftII (M : MonoidalData A) (B : BraidingData M) (a b c : A) :
    Path (M.tensor a (M.tensor b c)) (M.tensor (M.tensor c a) b) :=
  Path.trans (Path.symm (M.assoc a b c))
    (Path.trans (B.braid (M.tensor a b) c)
      (Path.symm (M.assoc c a b)))

/-- Right path of second hexagon:
    a⊗(b⊗c) →[id⊗σ] a⊗(c⊗b) →[α⁻¹] (a⊗c)⊗b →[σ⊗id] (c⊗a)⊗b -/
noncomputable def hexRightII (M : MonoidalData A) (B : BraidingData M) (a b c : A) :
    Path (M.tensor a (M.tensor b c)) (M.tensor (M.tensor c a) b) :=
  Path.trans (Path.congrArg (M.tensor a ·) (B.braid b c))
    (Path.trans (Path.symm (M.assoc a c b))
      (Path.congrArg (M.tensor · b) (B.braid a c)))

/-- Hexagon coherence: both hexagon axioms hold as path equalities. -/
structure HexagonAxioms (M : MonoidalData A) (B : BraidingData M) where
  hexI : (a b c : A) → hexLeftI M B a b c = hexRightI M B a b c
  hexII : (a b c : A) → hexLeftII M B a b c = hexRightII M B a b c

-- ============================================================================
-- §7  Symmetric Structure
-- ============================================================================

/-- Symmetry: braiding twice is the identity. -/
structure SymmetryAxiom (M : MonoidalData A) (B : BraidingData M) where
  symmetry : (a b : A) →
    Path.trans (B.braid a b) (B.braid b a) = Path.refl (M.tensor a b)

/-- The symmetry law alone already forces `braid` to record no steps. -/
theorem SymmetryAxiom.braid_steps {M : MonoidalData A} {B : BraidingData M}
    (S : SymmetryAxiom M B) (a b : A) : (B.braid a b).steps = [] := by
  have h := _root_.congrArg Path.steps (S.symmetry a b)
  exact (List.append_eq_nil_iff.mp h).1

/-- In a symmetric structure, braiding back is the inverse of braiding. -/
theorem SymmetryAxiom.braid_eq_braidInv {M : MonoidalData A} {B : BraidingData M}
    (S : SymmetryAxiom M B) (a b : A) : B.braid b a = B.braidInv a b :=
  (Path.ext_steps _ _).mpr ((S.braid_steps b a).trans (B.braidInv_steps a b).symm)

/-- A symmetric monoidal structure bundles all the pieces. -/
structure SymMonoidalData (A : Type u) extends MonoidalData A where
  braiding : BraidingData toMonoidalData
  sym : SymmetryAxiom toMonoidalData braiding
  coherence : MonoidalCoherence toMonoidalData
  hexagons : HexagonAxioms toMonoidalData braiding

-- ============================================================================
-- §8  The example: `Nat` under addition
-- ============================================================================

/-- `Nat` with `+` and `0`; no structure path records a step. -/
def natMonoidal : MonoidalData Nat where
  tensor := (· + ·)
  unit := 0
  assoc a b c := Path.mk [] (Nat.add_assoc a b c)
  assocInv a b c := Path.mk [] (Nat.add_assoc a b c).symm
  leftUnitor a := Path.mk [] (Nat.zero_add a)
  leftUnitorInv a := Path.mk [] (Nat.zero_add a).symm
  rightUnitor a := Path.mk [] (Nat.add_zero a)
  rightUnitorInv a := Path.mk [] (Nat.add_zero a).symm

/-- `Nat` under addition satisfies Mac Lane coherence. -/
theorem natMonoidal_coherent : MacLaneCoherence natMonoidal :=
  coherent_of_traceFree
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩

/-- `Nat` under addition is symmetric monoidal. Every law compares two paths
with empty traces. -/
noncomputable def natSymMonoidal : SymMonoidalData Nat where
  toMonoidalData := natMonoidal
  braiding :=
    { braid := fun a b => Path.mk [] (Nat.add_comm a b)
      braidInv := fun a b => Path.mk [] (Nat.add_comm a b).symm
      braidIso := fun _ _ => (Path.ext_steps _ _).mpr rfl
      braidIsoInv := fun _ _ => (Path.ext_steps _ _).mpr rfl }
  sym := ⟨fun _ _ => (Path.ext_steps _ _).mpr rfl⟩
  coherence :=
    { pentagon := fun _ _ _ _ => (Path.ext_steps _ _).mpr rfl
      triangle := fun _ _ => (Path.ext_steps _ _).mpr rfl }
  hexagons :=
    { hexI := fun _ _ _ => (Path.ext_steps _ _).mpr rfl
      hexII := fun _ _ _ => (Path.ext_steps _ _).mpr rfl }

-- ============================================================================
-- §9  Monoidal Functors (Lax and Strong)
-- ============================================================================

/-- A path functor acting on our type. -/
structure PathEndofunctor (A : Type u) where
  obj : A → A
  map : {a b : A} → Path a b → Path (obj a) (obj b)
  map_refl : (a : A) → map (Path.refl a) = Path.refl (obj a)
  map_trans : {a b c : A} → (p : Path a b) → (q : Path b c) →
    map (Path.trans p q) = Path.trans (map p) (map q)

/-- A lax monoidal functor between monoidal types. -/
structure LaxMonoidalFunctor (M N : MonoidalData A) extends PathEndofunctor A where
  epsilon : Path N.unit (obj M.unit)
  mu : (a b : A) → Path (N.tensor (obj a) (obj b)) (obj (M.tensor a b))
  -- Associativity coherence: the two ways around the associativity square agree
  assocCoh : (a b c : A) →
    Path.trans
      (Path.trans (tensorPath N (mu a b) (Path.refl (obj c))) (mu (M.tensor a b) c))
      (map (M.assoc a b c)) =
    Path.trans
      (Path.trans (N.assoc (obj a) (obj b) (obj c))
        (tensorPath N (Path.refl (obj a)) (mu b c)))
      (mu a (M.tensor b c))
  -- Unit coherence
  leftUnit : (a : A) →
    Path.trans
      (Path.trans (Path.congrArg (N.tensor · (obj a)) epsilon) (mu M.unit a))
      (map (M.leftUnitor a)) =
    N.leftUnitor (obj a)
  rightUnit : (a : A) →
    Path.trans
      (Path.trans (Path.congrArg (N.tensor (obj a) ·) epsilon) (mu a M.unit))
      (map (M.rightUnitor a)) =
    N.rightUnitor (obj a)

/-- A strong monoidal functor: `mu` and `epsilon` have two-sided inverses. -/
structure StrongMonoidalFunctor (M N : MonoidalData A) extends LaxMonoidalFunctor M N where
  epsilonInv : Path (obj M.unit) N.unit
  muInv : (a b : A) → Path (obj (M.tensor a b)) (N.tensor (obj a) (obj b))
  epsilonIso : Path.trans epsilon epsilonInv = Path.refl N.unit
  muIso : (a b : A) → Path.trans (mu a b) (muInv a b) = Path.refl (N.tensor (obj a) (obj b))
  epsilonIsoInv : Path.trans epsilonInv epsilon = Path.refl (obj M.unit)
  muIsoInv : (a b : A) →
    Path.trans (muInv a b) (mu a b) = Path.refl (obj (M.tensor a b))

/-- The identity is a strong monoidal functor. -/
noncomputable def StrongMonoidalFunctor.id (M : MonoidalData A) :
    StrongMonoidalFunctor M M where
  obj a := a
  map p := p
  map_refl _ := rfl
  map_trans _ _ := rfl
  epsilon := Path.refl _
  mu _ _ := Path.refl _
  assocCoh a b c := by simp [tensorPath]
  leftUnit a := by simp [Path.congrArg, Path.trans, Path.refl]
  rightUnit a := by simp [Path.congrArg, Path.trans, Path.refl]
  epsilonInv := Path.refl _
  muInv _ _ := Path.refl _
  epsilonIso := by simp
  muIso _ _ := by simp
  epsilonIsoInv := by simp
  muIsoInv _ _ := by simp

end SymmetricMonoidalDeep

end ComputationalPaths
