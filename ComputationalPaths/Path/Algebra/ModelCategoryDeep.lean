/-
# Model categories, with paths for their equations

Quillen's axioms for a model structure on a small category: weak equivalences,
fibrations and cofibrations with two-of-three, closure under retracts, the two
lifting axioms and the two factorizations.  The equations of the notions built
on them (retracts, lifts, factorizations, cylinders, path objects, homotopies,
Quillen pairs, derived functors) are also given as computational paths.
Limits and colimits are not asked for.

## Main results

- `ModelCat`: a model structure on a small category
- `ModelCat.isoModel`: isomorphisms as weak equivalences, on any category
- `isIso_of_trivCof_fib`: a trivial cofibration that is a fibration is invertible,
  so the three classes can't all be everything (`arrow_not_all`)
- `trivFib_iff_lifts`, `fib_iff_lifts`: trivial fibrations and fibrations are the maps
  with the lifting property (the retract argument)
- `model_id_weq`, `iso_mem`: identities and isomorphisms belong to all three classes
- `HomotopyRel.weq_iff`: of two left homotopic maps both or none is a weak equivalence
- `QuillenPair.right_trivFib`, `QuillenPair.right_fib`: the right adjoint preserves
  trivial fibrations and fibrations
- `DerivedFunctor.comparison`: a functor on a cofibrant replacement, compared with the functor

`CofGenData`, `SmallObjIteration` and `SimplicialEnrichment` are only numbers, as their
docstrings say.
-/

import ComputationalPaths.Path.Homotopy.NerveRealization

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace ModelCategoryDeep

open Path
open ComputationalPaths.Path.Homotopy.NerveRealization (SmallCatData SmallFunctor)

universe u v

-- ============================================================================
-- § 1. Morphism classification
-- ============================================================================

/-- Classification of morphisms in a model category. -/
inductive MorphType where
  | weq    : MorphType   -- weak equivalence
  | fib    : MorphType   -- fibration
  | cof    : MorphType   -- cofibration
  | trivFib : MorphType  -- trivial fibration (fib ∩ weq)
  | trivCof : MorphType  -- trivial cofibration (cof ∩ weq)
  deriving DecidableEq, Repr

/-- Retract data: the morphism f is a retract of the morphism g.  Composites are written in the
order in which the maps are applied. -/
structure RetractData (C : SmallCatData.{u}) where
  source : C.Obj
  target : C.Obj
  middle_source : C.Obj
  middle_target : C.Obj
  /-- The retract. -/
  f : C.Hom source target
  /-- The map of which it is a retract. -/
  g : C.Hom middle_source middle_target
  section_s : C.Hom source middle_source   -- source section
  retract_s : C.Hom middle_source source   -- source retraction
  section_t : C.Hom target middle_target   -- target section
  retract_t : C.Hom middle_target target   -- target retraction
  sec_ret_s : C.comp section_s retract_s = C.id source
  sec_ret_t : C.comp section_t retract_t = C.id target
  /-- The sections commute with f and g. -/
  section_square : C.comp f section_t = C.comp section_s g
  /-- The retractions commute with g and f. -/
  retract_square : C.comp g retract_t = C.comp retract_s f

/-- `f` is a retract of `g`. -/
def IsRetract (C : SmallCatData.{u}) {a b x y : C.Obj} (f : C.Hom a b) (g : C.Hom x y) : Prop :=
  ∃ (s : C.Hom a x) (r : C.Hom x a) (s' : C.Hom b y) (r' : C.Hom y b),
    C.comp s r = C.id a ∧ C.comp s' r' = C.id b ∧
      C.comp f s' = C.comp s g ∧ C.comp g r' = C.comp r f

theorem RetractData.isRetract {C : SmallCatData.{u}} (rd : RetractData C) :
    IsRetract C rd.f rd.g :=
  ⟨rd.section_s, rd.retract_s, rd.section_t, rd.retract_t, rd.sec_ret_s, rd.sec_ret_t,
    rd.section_square, rd.retract_square⟩

/-- `f` is invertible. -/
def IsIso (C : SmallCatData.{u}) {a b : C.Obj} (f : C.Hom a b) : Prop :=
  ∃ g : C.Hom b a, C.comp f g = C.id a ∧ C.comp g f = C.id b

-- ============================================================================
-- § 2. Lifting property data
-- ============================================================================

/-- A commuting square with sides i and p and a diagonal filler: `i · lift = top` and
`lift · p = bottom`. -/
structure LiftData (C : SmallCatData.{u}) where
  dom_i : C.Obj
  cod_i : C.Obj
  dom_p : C.Obj
  cod_p : C.Obj
  i : C.Hom dom_i cod_i
  p : C.Hom dom_p cod_p
  top : C.Hom dom_i dom_p
  bottom : C.Hom cod_i cod_p
  lift : C.Hom cod_i dom_p        -- the diagonal filler
  upper_comm : C.comp i lift = top
  lower_comm : C.comp lift p = bottom

/-- Lifting property witness with Path. -/
structure LiftWitness (C : SmallCatData.{u}) where
  data : LiftData C
  upper_path : Path (C.comp data.i data.lift) data.top
  lower_path : Path (C.comp data.lift data.p) data.bottom

noncomputable def mkLiftWitness {C : SmallCatData.{u}} (d : LiftData C) : LiftWitness C :=
  { data := d
    upper_path := Path.stepChain d.upper_comm
    lower_path := Path.stepChain d.lower_comm }

/-- i has the left lifting property against p: every commuting square has a filler. -/
def LiftsAgainst (C : SmallCatData.{u}) {a b x y : C.Obj} (i : C.Hom a b) (p : C.Hom x y) :
    Prop :=
  ∀ (top : C.Hom a x) (bottom : C.Hom b y), C.comp top p = C.comp i bottom →
    ∃ h : C.Hom b x, C.comp i h = top ∧ C.comp h p = bottom

-- ============================================================================
-- § 3. Model category data
-- ============================================================================

/-- A model structure on a small category: three classes of morphisms with two-of-three, closure
under retracts, lifting and factorization.  Finite limits and colimits are not part of the
data. -/
structure ModelCat where
  /-- The category. -/
  cat : SmallCatData.{u}
  isWeq : {a b : cat.Obj} → cat.Hom a b → Prop
  isFib : {a b : cat.Obj} → cat.Hom a b → Prop
  isCof : {a b : cat.Obj} → cat.Hom a b → Prop
  /-- Two-of-three. -/
  weq_comp : ∀ {a b c : cat.Obj} (f : cat.Hom a b) (g : cat.Hom b c),
    isWeq f → isWeq g → isWeq (cat.comp f g)
  weq_cancel_left : ∀ {a b c : cat.Obj} (f : cat.Hom a b) (g : cat.Hom b c),
    isWeq f → isWeq (cat.comp f g) → isWeq g
  weq_cancel_right : ∀ {a b c : cat.Obj} (f : cat.Hom a b) (g : cat.Hom b c),
    isWeq g → isWeq (cat.comp f g) → isWeq f
  /-- Closure under retracts. -/
  weq_retract : ∀ {a b x y : cat.Obj} (f : cat.Hom a b) (g : cat.Hom x y),
    IsRetract cat f g → isWeq g → isWeq f
  fib_retract : ∀ {a b x y : cat.Obj} (f : cat.Hom a b) (g : cat.Hom x y),
    IsRetract cat f g → isFib g → isFib f
  cof_retract : ∀ {a b x y : cat.Obj} (f : cat.Hom a b) (g : cat.Hom x y),
    IsRetract cat f g → isCof g → isCof f
  /-- Cofibrations lift against trivial fibrations. -/
  cof_lifts : ∀ {a b x y : cat.Obj} (i : cat.Hom a b) (p : cat.Hom x y),
    isCof i → isFib p → isWeq p → LiftsAgainst cat i p
  /-- Trivial cofibrations lift against fibrations. -/
  trivCof_lifts : ∀ {a b x y : cat.Obj} (i : cat.Hom a b) (p : cat.Hom x y),
    isCof i → isWeq i → isFib p → LiftsAgainst cat i p
  /-- Every map is a cofibration followed by a trivial fibration. -/
  factor_cof_trivFib : ∀ {a b : cat.Obj} (f : cat.Hom a b),
    ∃ (m : cat.Obj) (i : cat.Hom a m) (q : cat.Hom m b),
      isCof i ∧ isFib q ∧ isWeq q ∧ cat.comp i q = f
  /-- Every map is a trivial cofibration followed by a fibration. -/
  factor_trivCof_fib : ∀ {a b : cat.Obj} (f : cat.Hom a b),
    ∃ (m : cat.Obj) (i : cat.Hom a m) (q : cat.Hom m b),
      isCof i ∧ isWeq i ∧ isFib q ∧ cat.comp i q = f

/-- The objects. -/
def ModelCat.obj (mc : ModelCat.{u}) : Type u := mc.cat.Obj

def ModelCat.isTrivFib (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b) : Prop :=
  mc.isFib f ∧ mc.isWeq f

def ModelCat.isTrivCof (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b) : Prop :=
  mc.isCof f ∧ mc.isWeq f

/-- An invertible map lifts against every map. -/
theorem iso_lifts_left {C : SmallCatData.{u}} {a b x y : C.Obj} {i : C.Hom a b} (hi : IsIso C i)
    (p : C.Hom x y) : LiftsAgainst C i p := by
  obtain ⟨j, h1, h2⟩ := hi
  intro top bottom sq
  refine ⟨C.comp j top, ?_, ?_⟩
  · rw [← C.comp_assoc, h1, C.id_comp]
  · rw [C.comp_assoc, sq, ← C.comp_assoc, h2, C.id_comp]

/-- Every map lifts against an invertible map. -/
theorem iso_lifts_right {C : SmallCatData.{u}} {a b x y : C.Obj} (i : C.Hom a b)
    {p : C.Hom x y} (hp : IsIso C p) : LiftsAgainst C i p := by
  obtain ⟨q, h1, h2⟩ := hp
  intro top bottom sq
  refine ⟨C.comp bottom q, ?_, ?_⟩
  · rw [← C.comp_assoc, ← sq, C.comp_assoc, h1, C.comp_id]
  · rw [C.comp_assoc, h2, C.comp_id]

/-- Identities are invertible. -/
theorem isIso_id {C : SmallCatData.{u}} (a : C.Obj) : IsIso C (C.id a) :=
  ⟨C.id a, C.id_comp _, C.id_comp _⟩

/-- The model structure on any category with the isomorphisms as weak equivalences and all maps
as fibrations and cofibrations. -/
def ModelCat.isoModel (C : SmallCatData.{u}) : ModelCat.{u} where
  cat := C
  isWeq := fun f => IsIso C f
  isFib := fun _ => True
  isCof := fun _ => True
  weq_comp := by
    rintro a b c f g ⟨f', h1, h2⟩ ⟨g', h3, h4⟩
    refine ⟨C.comp g' f', ?_, ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc g, h3, C.id_comp, h1]
    · rw [C.comp_assoc, ← C.comp_assoc f', h2, C.id_comp, h4]
  weq_cancel_left := by
    rintro a b c f g ⟨f', h1, h2⟩ ⟨k, h3, h4⟩
    refine ⟨C.comp k f, ?_, ?_⟩
    · have e : g = C.comp f' (C.comp f g) := by rw [← C.comp_assoc, h2, C.id_comp]
      rw [e, C.comp_assoc, ← C.comp_assoc _ k, h3, C.id_comp, h2]
    · rw [C.comp_assoc, h4]
  weq_cancel_right := by
    rintro a b c f g ⟨g', h1, h2⟩ ⟨k, h3, h4⟩
    refine ⟨C.comp g k, ?_, ?_⟩
    · rw [← C.comp_assoc, h3]
    · have e : f = C.comp (C.comp f g) g' := by rw [C.comp_assoc, h1, C.comp_id]
      rw [e, C.comp_assoc, ← C.comp_assoc k, h4, C.id_comp, h1]
  weq_retract := by
    rintro a b x y f g ⟨s, r, s', r', h1, h2, h3, h4⟩ ⟨g', h5, h6⟩
    refine ⟨C.comp s' (C.comp g' r), ?_, ?_⟩
    · rw [← C.comp_assoc, h3, C.comp_assoc, ← C.comp_assoc g, h5, C.id_comp, h1]
    · rw [C.comp_assoc, C.comp_assoc, ← h4, ← C.comp_assoc g', h6, C.id_comp, h2]
  fib_retract := fun _ _ _ _ => trivial
  cof_retract := fun _ _ _ _ => trivial
  cof_lifts := fun i _ _ _ hp => iso_lifts_right i hp
  trivCof_lifts := fun _ p _ hi _ => iso_lifts_left hi p
  factor_cof_trivFib := fun f => ⟨_, f, C.id _, trivial, trivial, isIso_id _, C.comp_id f⟩
  factor_trivCof_fib := fun f => ⟨_, C.id _, f, trivial, isIso_id _, trivial, C.id_comp f⟩

/-- A trivial cofibration that is also a fibration is invertible: lift it against itself. -/
theorem isIso_of_trivCof_fib (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b)
    (hc : mc.isTrivCof f) (hf : mc.isFib f) : IsIso mc.cat f := by
  obtain ⟨h, h1, h2⟩ := mc.trivCof_lifts f f hc.1 hc.2 hf (mc.cat.id a) (mc.cat.id b)
    ((mc.cat.id_comp f).trans (mc.cat.comp_id f).symm)
  exact ⟨h, h1, h2⟩

/-- On the category `0 < 1` the three classes can't all contain every map. -/
theorem arrow_not_all :
    ¬ ∃ mc : ModelCat.{0}, mc.cat = Homotopy.NerveRealization.ordinal 1 ∧
      ∀ {a b : mc.cat.Obj} (f : mc.cat.Hom a b), mc.isWeq f ∧ mc.isFib f ∧ mc.isCof f := by
  rintro ⟨mc, hC, h⟩
  have key : ∀ C : SmallCatData.{0}, C = Homotopy.NerveRealization.ordinal 1 →
      ∃ (a b : C.Obj) (f : C.Hom a b), ¬ IsIso C f := by
    rintro _ rfl
    refine ⟨(0 : Fin 2), (1 : Fin 2), ⟨by decide⟩, ?_⟩
    rintro ⟨⟨g⟩, -⟩
    exact absurd (show (1 : Fin 2) ≤ 0 from g) (by decide)
  obtain ⟨a, b, f, hf⟩ := key _ hC
  exact hf (isIso_of_trivCof_fib mc f ⟨(h f).2.2, (h f).1⟩ (h f).2.1)

-- ============================================================================
-- § 4. Factorizations
-- ============================================================================

/-- Factorization of a morphism into (cofibration, trivial fibration). -/
structure CofTrivFibFact (mc : ModelCat.{u}) where
  source : mc.cat.Obj
  target : mc.cat.Obj
  middle : mc.cat.Obj
  /-- The map that is factored. -/
  map : mc.cat.Hom source target
  cofPart : mc.cat.Hom source middle     -- the cofibration component
  trivFibPart : mc.cat.Hom middle target -- the trivial fibration component
  cof_mem : mc.isCof cofPart
  trivFib_mem : mc.isTrivFib trivFibPart
  factorizes : mc.cat.comp cofPart trivFibPart = map

/-- Factorization into (trivial cofibration, fibration). -/
structure TrivCofFibFact (mc : ModelCat.{u}) where
  source : mc.cat.Obj
  target : mc.cat.Obj
  middle : mc.cat.Obj
  /-- The map that is factored. -/
  map : mc.cat.Hom source target
  trivCofPart : mc.cat.Hom source middle
  fibPart : mc.cat.Hom middle target
  trivCof_mem : mc.isTrivCof trivCofPart
  fib_mem : mc.isFib fibPart
  factorizes : mc.cat.comp trivCofPart fibPart = map

-- ============================================================================
-- § 5. Core theorems with paths
-- ============================================================================

section Classes

variable (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b)

-- 1. Trivial fibration implies fibration
theorem trivFib_is_fib (h : mc.isTrivFib f) : mc.isFib f := h.1

noncomputable def trivFib_is_fib_path (h : mc.isTrivFib f) :
    Path (mc.isFib f) True :=
  Path.stepChain (eq_true (trivFib_is_fib mc f h))

-- 2. Trivial fibration implies weak equivalence
theorem trivFib_is_weq (h : mc.isTrivFib f) : mc.isWeq f := h.2

noncomputable def trivFib_is_weq_path (h : mc.isTrivFib f) :
    Path (mc.isWeq f) True :=
  Path.stepChain (eq_true (trivFib_is_weq mc f h))

-- 3. Trivial cofibration implies cofibration
theorem trivCof_is_cof (h : mc.isTrivCof f) : mc.isCof f := h.1

noncomputable def trivCof_is_cof_path (h : mc.isTrivCof f) :
    Path (mc.isCof f) True :=
  Path.stepChain (eq_true (trivCof_is_cof mc f h))

-- 4. Trivial cofibration implies weak equivalence
theorem trivCof_is_weq (h : mc.isTrivCof f) : mc.isWeq f := h.2

noncomputable def trivCof_is_weq_path (h : mc.isTrivCof f) :
    Path (mc.isWeq f) True :=
  Path.stepChain (eq_true (trivCof_is_weq mc f h))

-- 5. If fib and weq then trivFib
theorem fib_weq_trivFib (hf : mc.isFib f) (hw : mc.isWeq f) : mc.isTrivFib f := ⟨hf, hw⟩

noncomputable def fib_weq_trivFib_path (hf : mc.isFib f) (hw : mc.isWeq f) :
    Path (mc.isTrivFib f) True :=
  Path.stepChain (eq_true (fib_weq_trivFib mc f hf hw))

-- 6. If cof and weq then trivCof
theorem cof_weq_trivCof (hc : mc.isCof f) (hw : mc.isWeq f) : mc.isTrivCof f := ⟨hc, hw⟩

noncomputable def cof_weq_trivCof_path (hc : mc.isCof f) (hw : mc.isWeq f) :
    Path (mc.isTrivCof f) True :=
  Path.stepChain (eq_true (cof_weq_trivCof mc f hc hw))

/-- Data-bearing certificate that a morphism is a trivial fibration. -/
structure TrivialFibrationCertificate where
  fib_witness : mc.isFib f
  weq_witness : mc.isWeq f
  fib_path : Path (mc.isFib f) True
  weq_path : Path (mc.isWeq f) True
  fib_weq_chain : Path (mc.isFib f) (mc.isWeq f)

/-- Extract concrete fibration and weak-equivalence paths from a trivial fibration. -/
noncomputable def trivialFibrationCertificate
    (h : mc.isTrivFib f) : TrivialFibrationCertificate mc f where
  fib_witness := trivFib_is_fib mc f h
  weq_witness := trivFib_is_weq mc f h
  fib_path := trivFib_is_fib_path mc f h
  weq_path := trivFib_is_weq_path mc f h
  fib_weq_chain := Path.trans (trivFib_is_fib_path mc f h)
    (Path.symm (trivFib_is_weq_path mc f h))

/-- Data-bearing certificate that a morphism is a trivial cofibration. -/
structure TrivialCofibrationCertificate where
  cof_witness : mc.isCof f
  weq_witness : mc.isWeq f
  cof_path : Path (mc.isCof f) True
  weq_path : Path (mc.isWeq f) True
  cof_weq_chain : Path (mc.isCof f) (mc.isWeq f)

/-- Extract concrete cofibration and weak-equivalence paths from a trivial cofibration. -/
noncomputable def trivialCofibrationCertificate
    (h : mc.isTrivCof f) : TrivialCofibrationCertificate mc f where
  cof_witness := trivCof_is_cof mc f h
  weq_witness := trivCof_is_weq mc f h
  cof_path := trivCof_is_cof_path mc f h
  weq_path := trivCof_is_weq_path mc f h
  cof_weq_chain := Path.trans (trivCof_is_cof_path mc f h)
    (Path.symm (trivCof_is_weq_path mc f h))

end Classes

-- ============================================================================
-- § 6. Factorization paths
-- ============================================================================

/-- Every map has a factorization of the first kind. -/
theorem exists_cofTrivFibFact (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b) :
    ∃ (m : mc.cat.Obj) (i : mc.cat.Hom a m) (q : mc.cat.Hom m b)
      (hi : mc.isCof i) (hq : mc.isTrivFib q) (h : mc.cat.comp i q = f),
      (⟨a, b, m, f, i, q, hi, hq, h⟩ : CofTrivFibFact mc).map = f := by
  obtain ⟨m, i, q, hi, hq, hw, h⟩ := mc.factor_cof_trivFib f
  exact ⟨m, i, q, hi, ⟨hq, hw⟩, h, rfl⟩

-- 7. CofTrivFib factorization witness
/-- The composite of the two parts is the map. -/
theorem cof_trivfib_sum {mc : ModelCat.{u}} (fact : CofTrivFibFact mc) :
    mc.cat.comp fact.cofPart fact.trivFibPart = fact.map :=
  fact.factorizes

noncomputable def cof_trivfib_sum_path {mc : ModelCat.{u}} (fact : CofTrivFibFact mc) :
    Path (mc.cat.comp fact.cofPart fact.trivFibPart) fact.map :=
  Path.stepChain fact.factorizes

-- 8. TrivCofFib factorization witness
/-- The composite of the two parts is the map. -/
theorem trivcof_fib_sum {mc : ModelCat.{u}} (fact : TrivCofFibFact mc) :
    mc.cat.comp fact.trivCofPart fact.fibPart = fact.map :=
  fact.factorizes

noncomputable def trivcof_fib_sum_path {mc : ModelCat.{u}} (fact : TrivCofFibFact mc) :
    Path (mc.cat.comp fact.trivCofPart fact.fibPart) fact.map :=
  Path.stepChain fact.factorizes

/-- Paths carried by a cofibration/trivial-fibration factorization: from the composite to the map,
and on to the map followed by an identity. -/
structure CofTrivFibFactCertificate {mc : ModelCat.{u}} (fact : CofTrivFibFact mc) where
  factor_path : Path (mc.cat.comp fact.cofPart fact.trivFibPart) fact.map
  swapped_target : Path fact.map (mc.cat.comp fact.map (mc.cat.id fact.target))
  composite_to_swapped : Path (mc.cat.comp fact.cofPart fact.trivFibPart)
    (mc.cat.comp fact.map (mc.cat.id fact.target))

/-- Build the concrete path certificate carried by a cofibration/trivial-fibration factorization. -/
noncomputable def cofTrivFibFactCertificate {mc : ModelCat.{u}} (fact : CofTrivFibFact mc) :
    CofTrivFibFactCertificate fact where
  factor_path := cof_trivfib_sum_path fact
  swapped_target := Path.stepChain (mc.cat.comp_id fact.map).symm
  composite_to_swapped := Path.trans (cof_trivfib_sum_path fact)
    (Path.stepChain (mc.cat.comp_id fact.map).symm)

/-- Paths carried by a trivial-cofibration/fibration factorization: from the composite to the map,
and on to the map followed by an identity. -/
structure TrivCofFibFactCertificate {mc : ModelCat.{u}} (fact : TrivCofFibFact mc) where
  factor_path : Path (mc.cat.comp fact.trivCofPart fact.fibPart) fact.map
  swapped_target : Path fact.map (mc.cat.comp fact.map (mc.cat.id fact.target))
  composite_to_swapped : Path (mc.cat.comp fact.trivCofPart fact.fibPart)
    (mc.cat.comp fact.map (mc.cat.id fact.target))

/-- Build the concrete path certificate carried by a trivial-cofibration/fibration factorization. -/
noncomputable def trivCofFibFactCertificate {mc : ModelCat.{u}} (fact : TrivCofFibFact mc) :
    TrivCofFibFactCertificate fact where
  factor_path := trivcof_fib_sum_path fact
  swapped_target := Path.stepChain (mc.cat.comp_id fact.map).symm
  composite_to_swapped := Path.trans (trivcof_fib_sum_path fact)
    (Path.stepChain (mc.cat.comp_id fact.map).symm)

-- 9. Factorization with initial source
/-- If the source has only one map to the target, as an initial object has, then the composite is
that map. -/
theorem cof_trivfib_zero_source {mc : ModelCat.{u}} (fact : CofTrivFibFact mc)
    (hs : ∀ g h : mc.cat.Hom fact.source fact.target, g = h)
    (g : mc.cat.Hom fact.source fact.target) :
    mc.cat.comp fact.cofPart fact.trivFibPart = g := hs _ _

noncomputable def cof_trivfib_zero_source_path {mc : ModelCat.{u}} (fact : CofTrivFibFact mc)
    (hs : ∀ g h : mc.cat.Hom fact.source fact.target, g = h)
    (g : mc.cat.Hom fact.source fact.target) :
    Path (mc.cat.comp fact.cofPart fact.trivFibPart) g :=
  Path.stepChain (cof_trivfib_zero_source fact hs g)

-- 10. Factorization commutativity
/-- Arithmetic only. -/
theorem fact_comm (a b : Nat) : a + b = b + a := by omega

noncomputable def fact_comm_path (a b : Nat) : Path (a + b) (b + a) :=
  Path.stepChain (fact_comm a b)

-- ============================================================================
-- § 7. Two-of-three property
-- ============================================================================

/-- Two composable maps and their composite.  By two-of-three, if two of the three are weak
equivalences, then so is the third. -/
structure TwoOfThree (mc : ModelCat.{u}) where
  source : mc.cat.Obj
  middle : mc.cat.Obj
  target : mc.cat.Obj
  fVal : mc.cat.Hom source middle
  gVal : mc.cat.Hom middle target
  gfVal : mc.cat.Hom source target
  compose_eq : gfVal = mc.cat.comp fVal gVal

-- 11. The third map is the composite
theorem two_of_three_compose {mc : ModelCat.{u}} (tot : TwoOfThree mc) :
    tot.gfVal = mc.cat.comp tot.fVal tot.gVal := tot.compose_eq

noncomputable def two_of_three_compose_path {mc : ModelCat.{u}} (tot : TwoOfThree mc) :
    Path tot.gfVal (mc.cat.comp tot.fVal tot.gVal) :=
  Path.stepChain tot.compose_eq

-- 12. If f is a weak equivalence, then the composite is one exactly if g is
theorem two_of_three_zero_f {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hf : mc.isWeq tot.fVal) : mc.isWeq tot.gfVal = mc.isWeq tot.gVal := by
  rw [tot.compose_eq]
  exact propext ⟨mc.weq_cancel_left _ _ hf, mc.weq_comp _ _ hf⟩

noncomputable def two_of_three_zero_f_path {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hf : mc.isWeq tot.fVal) : Path (mc.isWeq tot.gfVal) (mc.isWeq tot.gVal) :=
  Path.stepChain (two_of_three_zero_f tot hf)

-- 13. If g is a weak equivalence, then the composite is one exactly if f is
theorem two_of_three_zero_g {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hg : mc.isWeq tot.gVal) : mc.isWeq tot.gfVal = mc.isWeq tot.fVal := by
  rw [tot.compose_eq]
  exact propext ⟨mc.weq_cancel_right _ _ hg, fun hf => mc.weq_comp _ _ hf hg⟩

noncomputable def two_of_three_zero_g_path {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hg : mc.isWeq tot.gVal) : Path (mc.isWeq tot.gfVal) (mc.isWeq tot.fVal) :=
  Path.stepChain (two_of_three_zero_g tot hg)

-- 14. If both are weak equivalences, then so is the composite
theorem two_of_three_both_zero {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hf : mc.isWeq tot.fVal) (hg : mc.isWeq tot.gVal) : mc.isWeq tot.gfVal := by
  rw [tot.compose_eq]
  exact mc.weq_comp _ _ hf hg

noncomputable def two_of_three_both_zero_path {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hf : mc.isWeq tot.fVal) (hg : mc.isWeq tot.gVal) : Path (mc.isWeq tot.gfVal) True :=
  Path.stepChain (eq_true (two_of_three_both_zero tot hf hg))

-- ============================================================================
-- § 8. Retract argument
-- ============================================================================

-- 15. Retract section-retraction identity (source)
theorem retract_sr_s {C : SmallCatData.{u}} (rd : RetractData C) :
    C.comp rd.section_s rd.retract_s = C.id rd.source := rd.sec_ret_s

noncomputable def retract_sr_s_path {C : SmallCatData.{u}} (rd : RetractData C) :
    Path (C.comp rd.section_s rd.retract_s) (C.id rd.source) :=
  Path.stepChain rd.sec_ret_s

-- 16. Retract section-retraction identity (target)
theorem retract_sr_t {C : SmallCatData.{u}} (rd : RetractData C) :
    C.comp rd.section_t rd.retract_t = C.id rd.target := rd.sec_ret_t

noncomputable def retract_sr_t_path {C : SmallCatData.{u}} (rd : RetractData C) :
    Path (C.comp rd.section_t rd.retract_t) (C.id rd.target) :=
  Path.stepChain rd.sec_ret_t

/-- If `p = i q` and `i` lifts against `p`, then `p` is a retract of `q`. -/
theorem isRetract_of_lifts {C : SmallCatData.{u}} {a b m : C.Obj} {p : C.Hom a b}
    {i : C.Hom a m} {q : C.Hom m b} (h : C.comp i q = p) (hl : LiftsAgainst C i p) :
    IsRetract C p q := by
  obtain ⟨r, h1, h2⟩ := hl (C.id a) q ((C.id_comp p).trans h.symm)
  exact ⟨i, r, C.id b, C.id b, h1, C.id_comp _, (C.comp_id p).trans h.symm,
    (C.comp_id q).trans h2.symm⟩

/-- The trivial fibrations are the maps against which all cofibrations lift. -/
theorem trivFib_iff_lifts (mc : ModelCat.{u}) {x y : mc.cat.Obj} (p : mc.cat.Hom x y) :
    mc.isTrivFib p ↔ ∀ {a b : mc.cat.Obj} (i : mc.cat.Hom a b), mc.isCof i →
      LiftsAgainst mc.cat i p := by
  constructor
  · exact fun hp _ _ i hi => mc.cof_lifts i p hi hp.1 hp.2
  · intro hl
    obtain ⟨m, i, q, hi, hq, hw, h⟩ := mc.factor_cof_trivFib p
    have hr := isRetract_of_lifts h (hl i hi)
    exact ⟨mc.fib_retract p q hr hq, mc.weq_retract p q hr hw⟩

/-- The fibrations are the maps against which all trivial cofibrations lift. -/
theorem fib_iff_lifts (mc : ModelCat.{u}) {x y : mc.cat.Obj} (p : mc.cat.Hom x y) :
    mc.isFib p ↔ ∀ {a b : mc.cat.Obj} (i : mc.cat.Hom a b), mc.isTrivCof i →
      LiftsAgainst mc.cat i p := by
  constructor
  · exact fun hp _ _ i hi => mc.trivCof_lifts i p hi.1 hi.2 hp
  · intro hl
    obtain ⟨m, i, q, hi, hw, hq, h⟩ := mc.factor_trivCof_fib p
    exact mc.fib_retract p q (isRetract_of_lifts h (hl i ⟨hi, hw⟩)) hq

-- 60. Identities are weak equivalences
/-- An identity is a weak equivalence: it is a trivial fibration, because every map lifts against
it. -/
theorem model_id_weq (mc : ModelCat.{u}) (a : mc.cat.Obj) : mc.isWeq (mc.cat.id a) :=
  ((trivFib_iff_lifts mc (mc.cat.id a)).mpr fun i _ => iso_lifts_right i (isIso_id a)).2

noncomputable def model_id_weq_path (mc : ModelCat.{u}) (a : mc.cat.Obj) :
    Path (mc.isWeq (mc.cat.id a)) True :=
  Path.stepChain (eq_true (model_id_weq mc a))

/-- Isomorphisms belong to all three classes. -/
theorem iso_mem (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b)
    (hf : IsIso mc.cat f) : mc.isWeq f ∧ mc.isFib f ∧ mc.isCof f := by
  have h := (trivFib_iff_lifts mc f).mpr fun i _ => iso_lifts_right i hf
  refine ⟨h.2, h.1, ?_⟩
  obtain ⟨m, i, q, hi, hq, hw, hc⟩ := mc.factor_cof_trivFib f
  obtain ⟨r, h1, h2⟩ := iso_lifts_left hf q i (mc.cat.id b) (hc.trans (mc.cat.comp_id f).symm)
  exact mc.cof_retract f i ⟨mc.cat.id a, mc.cat.id a, r, q, mc.cat.id_comp _, h2,
    h1.trans (mc.cat.id_comp i).symm, hc.trans (mc.cat.id_comp f).symm⟩ hi

-- ============================================================================
-- § 9. Cylinder objects and homotopy
-- ============================================================================

/-- Cylinder object: two maps into it that have the same weak equivalence as a common retraction.
That the two maps form a cofibration out of the coproduct isn't asked for. -/
structure CylinderObj (mc : ModelCat.{u}) where
  obj : mc.cat.Obj
  cylObj : mc.cat.Obj
  incl0 : mc.cat.Hom obj cylObj
  incl1 : mc.cat.Hom obj cylObj
  proj : mc.cat.Hom cylObj obj
  proj_incl0 : mc.cat.comp incl0 proj = mc.cat.id obj
  proj_incl1 : mc.cat.comp incl1 proj = mc.cat.id obj
  proj_weq : mc.isWeq proj

/-- The object itself as a cylinder. -/
def CylinderObj.constant (mc : ModelCat.{u}) (a : mc.cat.Obj) : CylinderObj mc where
  obj := a
  cylObj := a
  incl0 := mc.cat.id a
  incl1 := mc.cat.id a
  proj := mc.cat.id a
  proj_incl0 := mc.cat.id_comp _
  proj_incl1 := mc.cat.id_comp _
  proj_weq := model_id_weq mc a

/-- Both inclusions are weak equivalences. -/
theorem CylinderObj.incl_weq {mc : ModelCat.{u}} (c : CylinderObj mc) :
    mc.isWeq c.incl0 ∧ mc.isWeq c.incl1 :=
  ⟨mc.weq_cancel_right _ _ c.proj_weq (c.proj_incl0 ▸ model_id_weq mc c.obj),
    mc.weq_cancel_right _ _ c.proj_weq (c.proj_incl1 ▸ model_id_weq mc c.obj)⟩

/-- A left homotopy between two maps f and g: a map out of a cylinder that is f at one end and g at
the other. -/
structure HomotopyRel (mc : ModelCat.{u}) where
  cylinder : CylinderObj mc
  target : mc.cat.Obj
  fVal : mc.cat.Hom cylinder.obj target
  gVal : mc.cat.Hom cylinder.obj target
  homotopy : mc.cat.Hom cylinder.cylObj target
  homotopy_eq : mc.cat.comp cylinder.incl0 homotopy = fVal ∧
    mc.cat.comp cylinder.incl1 homotopy = gVal

/-- The source of the two maps. -/
def HomotopyRel.source {mc : ModelCat.{u}} (hr : HomotopyRel mc) : mc.cat.Obj := hr.cylinder.obj

-- 17. The ends of a homotopy
theorem homotopy_sum {mc : ModelCat.{u}} (hr : HomotopyRel mc) :
    mc.cat.comp hr.cylinder.incl0 hr.homotopy = hr.fVal ∧
      mc.cat.comp hr.cylinder.incl1 hr.homotopy = hr.gVal := hr.homotopy_eq

/-- The first end. -/
noncomputable def homotopy_sum_path {mc : ModelCat.{u}} (hr : HomotopyRel mc) :
    Path (mc.cat.comp hr.cylinder.incl0 hr.homotopy) hr.fVal :=
  Path.stepChain hr.homotopy_eq.1

/-- The second end. -/
noncomputable def homotopy_end_path {mc : ModelCat.{u}} (hr : HomotopyRel mc) :
    Path (mc.cat.comp hr.cylinder.incl1 hr.homotopy) hr.gVal :=
  Path.stepChain hr.homotopy_eq.2

/-- A map is homotopic to itself. -/
def HomotopyRel.refl (mc : ModelCat.{u}) {a b : mc.cat.Obj} (f : mc.cat.Hom a b) :
    HomotopyRel mc where
  cylinder := .constant mc a
  target := b
  fVal := f
  gVal := f
  homotopy := f
  homotopy_eq := ⟨mc.cat.id_comp f, mc.cat.id_comp f⟩

/-- Reversing a homotopy, by exchanging the ends of the cylinder. -/
def HomotopyRel.symm {mc : ModelCat.{u}} (hr : HomotopyRel mc) : HomotopyRel mc where
  cylinder :=
    { hr.cylinder with
      incl0 := hr.cylinder.incl1
      incl1 := hr.cylinder.incl0
      proj_incl0 := hr.cylinder.proj_incl1
      proj_incl1 := hr.cylinder.proj_incl0 }
  target := hr.target
  fVal := hr.gVal
  gVal := hr.fVal
  homotopy := hr.homotopy
  homotopy_eq := ⟨hr.homotopy_eq.2, hr.homotopy_eq.1⟩

/-- Of two homotopic maps both are weak equivalences or none is. -/
theorem HomotopyRel.weq_iff {mc : ModelCat.{u}} (hr : HomotopyRel mc) :
    mc.isWeq hr.fVal ↔ mc.isWeq hr.gVal := by
  have h0 := hr.cylinder.incl_weq.1
  have h1 := hr.cylinder.incl_weq.2
  rw [← hr.homotopy_eq.1, ← hr.homotopy_eq.2]
  exact ⟨fun h => mc.weq_comp _ _ h1 (mc.weq_cancel_left _ _ h0 h),
    fun h => mc.weq_comp _ _ h0 (mc.weq_cancel_left _ _ h1 h)⟩

/-! The statements up to the next section are arithmetic of natural numbers and say nothing about homotopies.
For those see `HomotopyRel.refl` and `HomotopyRel.symm`. -/

-- 18.
/-- Arithmetic only. -/
theorem homotopy_refl_sum (n : Nat) : n + n = n * 2 := by omega

noncomputable def homotopy_refl_sum_path (n : Nat) : Path (n + n) (n * 2) :=
  Path.stepChain (homotopy_refl_sum n)

-- 19.
/-- Arithmetic only. -/
theorem homotopy_sym_sum (a b : Nat) : a + b = b + a := by omega

noncomputable def homotopy_sym_sum_path (a b : Nat) : Path (a + b) (b + a) :=
  Path.stepChain (homotopy_sym_sum a b)

-- 20.
/-- Arithmetic only. -/
theorem homotopy_zero_left (n : Nat) : 0 + n = n := by omega

noncomputable def homotopy_zero_left_path (n : Nat) : Path (0 + n) n :=
  Path.stepChain (homotopy_zero_left n)

-- 21.
/-- Arithmetic only. -/
theorem homotopy_zero_right (n : Nat) : n + 0 = n := by omega

noncomputable def homotopy_zero_right_path (n : Nat) : Path (n + 0) n :=
  Path.stepChain (homotopy_zero_right n)

-- ============================================================================
-- § 10. Quillen adjunction
-- ============================================================================

/-- A Quillen pair between model categories: a functor `left` that preserves cofibrations and
trivial cofibrations, a functor `right`, and an adjunction given by natural bijections of
morphisms.  The right adjoint then preserves fibrations and trivial fibrations
(`QuillenPair.right_fib`, `QuillenPair.right_trivFib`). -/
structure QuillenPair (mc : ModelCat.{u}) (nc : ModelCat.{v}) where
  leftVal : mc.cat.Obj → nc.cat.Obj    -- left adjoint on objects
  rightVal : nc.cat.Obj → mc.cat.Obj   -- right adjoint on objects
  leftMap : ∀ {a b}, mc.cat.Hom a b → nc.cat.Hom (leftVal a) (leftVal b)
  rightMap : ∀ {x y}, nc.cat.Hom x y → mc.cat.Hom (rightVal x) (rightVal y)
  left_id : ∀ a, leftMap (mc.cat.id a) = nc.cat.id (leftVal a)
  left_comp : ∀ {a b c} (f : mc.cat.Hom a b) (g : mc.cat.Hom b c),
    leftMap (mc.cat.comp f g) = nc.cat.comp (leftMap f) (leftMap g)
  right_id : ∀ x, rightMap (nc.cat.id x) = mc.cat.id (rightVal x)
  right_comp : ∀ {x y z} (f : nc.cat.Hom x y) (g : nc.cat.Hom y z),
    rightMap (nc.cat.comp f g) = mc.cat.comp (rightMap f) (rightMap g)
  /-- The bijection between maps `F a → x` and maps `a → G x`. -/
  transpose : ∀ {a x}, nc.cat.Hom (leftVal a) x → mc.cat.Hom a (rightVal x)
  untranspose : ∀ {a x}, mc.cat.Hom a (rightVal x) → nc.cat.Hom (leftVal a) x
  adjunction : ∀ {a x} (f : nc.cat.Hom (leftVal a) x), untranspose (transpose f) = f
  adjunction' : ∀ {a x} (f : mc.cat.Hom a (rightVal x)), transpose (untranspose f) = f
  /-- Naturality in the first variable. -/
  transpose_left : ∀ {a b x} (f : mc.cat.Hom a b) (g : nc.cat.Hom (leftVal b) x),
    transpose (nc.cat.comp (leftMap f) g) = mc.cat.comp f (transpose g)
  /-- Naturality in the second variable. -/
  transpose_right : ∀ {a x y} (g : nc.cat.Hom (leftVal a) x) (f : nc.cat.Hom x y),
    transpose (nc.cat.comp g f) = mc.cat.comp (transpose g) (rightMap f)
  left_cof : ∀ {a b} (f : mc.cat.Hom a b), mc.isCof f → nc.isCof (leftMap f)
  left_trivCof : ∀ {a b} (f : mc.cat.Hom a b), mc.isTrivCof f → nc.isTrivCof (leftMap f)

namespace QuillenPair

/-- The identity Quillen pair. -/
def id (mc : ModelCat.{u}) : QuillenPair mc mc where
  leftVal := fun a => a
  rightVal := fun a => a
  leftMap := fun f => f
  rightMap := fun f => f
  left_id := fun _ => rfl
  left_comp := fun _ _ => rfl
  right_id := fun _ => rfl
  right_comp := fun _ _ => rfl
  transpose := fun f => f
  untranspose := fun f => f
  adjunction := fun _ => rfl
  adjunction' := fun _ => rfl
  transpose_left := fun _ _ => rfl
  transpose_right := fun _ _ => rfl
  left_cof := fun _ h => h
  left_trivCof := fun _ h => h

variable {mc : ModelCat.{u}} {nc : ModelCat.{v}} (qp : QuillenPair mc nc)

/-- Transposing a lifting problem: `i` lifts against `G p` if `F i` lifts against `p`. -/
theorem lifts_right {a b : mc.cat.Obj} {x y : nc.cat.Obj} (i : mc.cat.Hom a b)
    (p : nc.cat.Hom x y) (h : LiftsAgainst nc.cat (qp.leftMap i) p) :
    LiftsAgainst mc.cat i (qp.rightMap p) := by
  intro top bottom sq
  obtain ⟨k, h1, h2⟩ := h (qp.untranspose top) (qp.untranspose bottom) (by
    rw [← qp.adjunction (nc.cat.comp (qp.untranspose top) p), qp.transpose_right, qp.adjunction',
      sq, ← qp.adjunction (nc.cat.comp (qp.leftMap i) _), qp.transpose_left, qp.adjunction'])
  refine ⟨qp.transpose k, ?_, ?_⟩
  · rw [← qp.transpose_left, h1, qp.adjunction']
  · rw [← qp.transpose_right, h2, qp.adjunction']

/-- The right adjoint preserves trivial fibrations. -/
theorem right_trivFib {x y : nc.cat.Obj} (p : nc.cat.Hom x y) (hp : nc.isTrivFib p) :
    mc.isTrivFib (qp.rightMap p) :=
  (trivFib_iff_lifts mc _).mpr fun i hi =>
    qp.lifts_right i p (nc.cof_lifts _ _ (qp.left_cof i hi) hp.1 hp.2)

/-- The right adjoint preserves fibrations. -/
theorem right_fib {x y : nc.cat.Obj} (p : nc.cat.Hom x y) (hp : nc.isFib p) :
    mc.isFib (qp.rightMap p) :=
  (fib_iff_lifts mc _).mpr fun i hi =>
    qp.lifts_right i p (nc.trivCof_lifts _ _ (qp.left_trivCof i hi).1 (qp.left_trivCof i hi).2 hp)

end QuillenPair

section QuillenPaths

variable {mc : ModelCat.{u}} {nc : ModelCat.{v}} (qp : QuillenPair mc nc)

-- 22. Quillen adjunction identity
/-- Transposing twice gives the map back. -/
theorem quillen_adj {a : mc.cat.Obj} {x : nc.cat.Obj} (f : nc.cat.Hom (qp.leftVal a) x) :
    qp.untranspose (qp.transpose f) = f := qp.adjunction f

noncomputable def quillen_adj_path {a : mc.cat.Obj} {x : nc.cat.Obj}
    (f : nc.cat.Hom (qp.leftVal a) x) :
    Path (qp.untranspose (qp.transpose f)) f :=
  Path.stepChain (qp.adjunction f)

-- 23. The triangle identity
/-- `F` of the unit followed by the counit is an identity. -/
theorem quillen_adj_zero (a : mc.cat.Obj) :
    nc.cat.comp (qp.leftMap (qp.transpose (nc.cat.id (qp.leftVal a))))
      (qp.untranspose (mc.cat.id (qp.rightVal (qp.leftVal a)))) = nc.cat.id (qp.leftVal a) := by
  rw [← qp.adjunction (nc.cat.comp _ _), qp.transpose_left, qp.adjunction', mc.cat.comp_id,
    qp.adjunction]

noncomputable def quillen_adj_zero_path (a : mc.cat.Obj) :
    Path (nc.cat.comp (qp.leftMap (qp.transpose (nc.cat.id (qp.leftVal a))))
      (qp.untranspose (mc.cat.id (qp.rightVal (qp.leftVal a))))) (nc.cat.id (qp.leftVal a)) :=
  Path.stepChain (quillen_adj_zero qp a)

end QuillenPaths

-- ============================================================================
-- § 11. Derived functors
-- ============================================================================

/-- An object is cofibrant if maps out of it lift along trivial fibrations.  If there is an
initial object, this says that the map from it is a cofibration, by the dual of
`trivFib_iff_lifts`. -/
def IsCofibrant (mc : ModelCat.{u}) (a : mc.cat.Obj) : Prop :=
  ∀ {x y : mc.cat.Obj} (p : mc.cat.Hom x y), mc.isTrivFib p → ∀ g : mc.cat.Hom a y,
    ∃ h : mc.cat.Hom a x, mc.cat.comp h p = g

/-- A cofibrant replacement: for every object a weak equivalence from a cofibrant one. -/
structure CofibrantReplacement (mc : ModelCat.{u}) where
  obj : mc.cat.Obj → mc.cat.Obj
  map : ∀ a, mc.cat.Hom (obj a) a
  map_weq : ∀ a, mc.isWeq (map a)
  cofibrant : ∀ a, IsCofibrant mc (obj a)

/-- For isomorphisms as weak equivalences every object is cofibrant. -/
def CofibrantReplacement.isoModel (C : SmallCatData.{u}) :
    CofibrantReplacement (ModelCat.isoModel C) where
  obj := fun a => a
  map := C.id
  map_weq := isIso_id
  cofibrant := by
    rintro a x y p ⟨-, q, -, h⟩ g
    exact ⟨C.comp g q, (C.comp_assoc g q p).trans ((_root_.congrArg _ h).trans (C.comp_id g))⟩

/-- The data of a left derived functor on objects: a functor and a cofibrant replacement.  The
derived functor is the functor on the replacement (`DerivedFunctor.derived`), with the comparison
`DerivedFunctor.comparison` to the functor itself.  The replacement is chosen for objects only, so
the action of the derived functor on morphisms of the homotopy category, and that it is the
universal functor with such a comparison, are not recorded. -/
structure DerivedFunctor (mc : ModelCat.{u}) (D : SmallCatData.{v}) where
  /-- The functor that is derived. -/
  functor : SmallFunctor mc.cat D
  replacement : CofibrantReplacement mc

/-- The functor that is derived, on objects. -/
def DerivedFunctor.original {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D) : mc.cat.Obj → D.Obj := df.functor.obj

/-- The derived functor on objects: the functor on the replacement. -/
def DerivedFunctor.derived {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D) (n : mc.cat.Obj) : D.Obj := df.original (df.replacement.obj n)

theorem DerivedFunctor.derives_eq {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D) (n : mc.cat.Obj) :
    df.derived n = df.original (df.replacement.obj n) := rfl

/-- The comparison from the derived functor to the functor: the functor on the weak equivalence
from the replacement. -/
def DerivedFunctor.comparison {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D) (n : mc.cat.Obj) : D.Hom (df.derived n) (df.original n) :=
  df.functor.map (df.replacement.map n)

/-- A functor sends isomorphisms to isomorphisms. -/
theorem isIso_map {C : SmallCatData.{u}} {D : SmallCatData.{v}} (F : SmallFunctor C D)
    {a b : C.Obj} {f : C.Hom a b} (hf : IsIso C f) : IsIso D (F.map f) := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨F.map g, by rw [← F.map_comp, h1, F.map_id], by rw [← F.map_comp, h2, F.map_id]⟩

/-- If the functor inverts the weak equivalences, it agrees with its derived functor: the
comparison is an isomorphism. -/
theorem DerivedFunctor.comparison_isIso {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D)
    (h : ∀ {a b} (f : mc.cat.Hom a b), mc.isWeq f → IsIso D (df.functor.map f))
    (n : mc.cat.Obj) : IsIso D (df.comparison n) :=
  h _ (df.replacement.map_weq n)

/-- For isomorphisms as weak equivalences the comparison is always an isomorphism. -/
theorem DerivedFunctor.comparison_isIso_isoModel {C : SmallCatData.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor (ModelCat.isoModel C) D) (n : C.Obj) : IsIso D (df.comparison n) :=
  df.comparison_isIso (fun _ hf => isIso_map df.functor hf) n

/-- Not every map on objects can be derived: exchanging the objects of the category `0 < 1`
doesn't come from a functor. -/
theorem swap_not_derived
    (df : DerivedFunctor (ModelCat.isoModel (Homotopy.NerveRealization.ordinal 1))
      (Homotopy.NerveRealization.ordinal 1)) :
    ¬ (df.original (0 : Fin 2) = (1 : Fin 2) ∧ df.original (1 : Fin 2) = (0 : Fin 2)) := by
  rintro ⟨h0, h1⟩
  have h : @LE.le (Fin 2) _ (df.original (0 : Fin 2)) (df.original (1 : Fin 2)) :=
    (df.functor.map (a := (0 : Fin 2)) (b := (1 : Fin 2)) ⟨by decide⟩).down
  rw [h0, h1] at h
  exact absurd h (by decide)

/-- The replacement on objects. -/
def DerivedFunctor.cofibrant_replacement {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D) : mc.cat.Obj → mc.cat.Obj := df.replacement.obj

section Derived

variable {mc : ModelCat.{u}} {D : SmallCatData.{v}}

-- 24. Derived equals original on replacement
theorem derived_eq_orig (df : DerivedFunctor mc D) (n : mc.cat.Obj) :
    df.derived n = df.original (df.cofibrant_replacement n) := df.derives_eq n

noncomputable def derived_eq_orig_path (df : DerivedFunctor mc D) (n : mc.cat.Obj) :
    Path (df.derived n) (df.original (df.cofibrant_replacement n)) :=
  Path.stepChain (df.derives_eq n)

-- 25. Constant derived functor
def DerivedFunctor.const (R : CofibrantReplacement mc) (c : D.Obj) : DerivedFunctor mc D where
  functor :=
    { obj := fun _ => c
      map := fun _ => D.id c
      map_id := fun _ => rfl
      map_comp := fun _ _ => (D.id_comp _).symm }
  replacement := R

theorem derived_const_val (R : CofibrantReplacement mc) (c : D.Obj) (n : mc.cat.Obj) :
    (DerivedFunctor.const R c).derived n = c := rfl

noncomputable def derived_const_val_path (R : CofibrantReplacement mc) (c : D.Obj)
    (n : mc.cat.Obj) : Path ((DerivedFunctor.const R c).derived n) c :=
  Path.stepChain (derived_const_val R c n)

-- 26. Constant original value
theorem derived_const_orig (R : CofibrantReplacement mc) (c : D.Obj) (n : mc.cat.Obj) :
    (DerivedFunctor.const R c).original n = c := rfl

noncomputable def derived_const_orig_path (R : CofibrantReplacement mc) (c : D.Obj)
    (n : mc.cat.Obj) : Path ((DerivedFunctor.const R c).original n) c :=
  Path.stepChain (derived_const_orig R c n)

end Derived

-- ============================================================================
-- § 12. Cofibrant generation
-- ============================================================================

/-- A model category is cofibrantly generated by two families of maps: the trivial fibrations are
the maps against which the first family lifts, and the fibrations those against which the
second lifts.  The smallness of the sources isn't recorded. -/
structure CofibrantlyGenerated (mc : ModelCat.{u}) where
  I : Type u
  J : Type u
  src : I → mc.cat.Obj
  tgt : I → mc.cat.Obj
  genCof : ∀ i, mc.cat.Hom (src i) (tgt i)
  src' : J → mc.cat.Obj
  tgt' : J → mc.cat.Obj
  genTrivCof : ∀ j, mc.cat.Hom (src' j) (tgt' j)
  trivFib_iff : ∀ {x y} (p : mc.cat.Hom x y),
    mc.isTrivFib p ↔ ∀ i, LiftsAgainst mc.cat (genCof i) p
  fib_iff : ∀ {x y} (p : mc.cat.Hom x y),
    mc.isFib p ↔ ∀ j, LiftsAgainst mc.cat (genTrivCof j) p

/-- Two numbers and their sum, meant as the numbers of generating cofibrations and generating trivial
cofibrations.  It says nothing about a model category; for that see `CofibrantlyGenerated`. -/
structure CofGenData where
  genCofCard : Nat     -- number of generating cofibrations
  genTrivCofCard : Nat -- number of generating trivial cofibrations
  totalCard : Nat
  total_eq : totalCard = genCofCard + genTrivCofCard

-- 27. Total generators
theorem cofgen_total (cg : CofGenData) :
    cg.totalCard = cg.genCofCard + cg.genTrivCofCard := cg.total_eq

noncomputable def cofgen_total_path (cg : CofGenData) :
    Path cg.totalCard (cg.genCofCard + cg.genTrivCofCard) :=
  Path.stepChain cg.total_eq

-- 28. Zero generating cofibrations
theorem cofgen_zero_cof (cg : CofGenData) (hc : cg.genCofCard = 0) :
    cg.totalCard = cg.genTrivCofCard := by
  rw [cg.total_eq, hc]; simp

noncomputable def cofgen_zero_cof_path (cg : CofGenData) (hc : cg.genCofCard = 0) :
    Path cg.totalCard cg.genTrivCofCard :=
  Path.stepChain (cofgen_zero_cof cg hc)

-- 29. Zero generating trivial cofibrations
theorem cofgen_zero_trivcof (cg : CofGenData) (ht : cg.genTrivCofCard = 0) :
    cg.totalCard = cg.genCofCard := by
  rw [cg.total_eq, ht]; simp

noncomputable def cofgen_zero_trivcof_path (cg : CofGenData) (ht : cg.genTrivCofCard = 0) :
    Path cg.totalCard cg.genCofCard :=
  Path.stepChain (cofgen_zero_trivcof cg ht)

-- 30. Both zero implies total zero
theorem cofgen_both_zero (cg : CofGenData)
    (hc : cg.genCofCard = 0) (ht : cg.genTrivCofCard = 0) :
    cg.totalCard = 0 := by
  rw [cg.total_eq, hc, ht]

noncomputable def cofgen_both_zero_path (cg : CofGenData)
    (hc : cg.genCofCard = 0) (ht : cg.genTrivCofCard = 0) :
    Path cg.totalCard 0 :=
  Path.stepChain (cofgen_both_zero cg hc ht)

-- ============================================================================
-- § 13. Small object argument
-- ============================================================================

/-- Numbers of cells: how many are added at each step, and how many there are up to that step.  It is
a count for the small object argument, not the construction itself. -/
structure SmallObjIteration where
  step : Nat
  cellCount : Nat → Nat  -- cells added at each step
  cumulative : Nat → Nat  -- cumulative cell count
  cumulative_zero : cumulative 0 = cellCount 0
  cumulative_succ : ∀ k, cumulative (k + 1) = cumulative k + cellCount (k + 1)

noncomputable def SmallObjIteration.mk_simple (n : Nat) : SmallObjIteration :=
  { step := n, cellCount := fun k => k, cumulative := fun k => k * (k + 1) / 2
    cumulative_zero := rfl
    cumulative_succ := fun k => by
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.mul_comm (k + 1) (k + 1 + 1), Nat.add_assoc k 1 1, Nat.add_mul]
      show (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1)
      omega }

-- 31. Simple iteration step
theorem small_obj_simple_step (n : Nat) :
    (SmallObjIteration.mk_simple n).step = n := rfl

noncomputable def small_obj_simple_step_path (n : Nat) :
    Path (SmallObjIteration.mk_simple n).step n :=
  Path.stepChain (small_obj_simple_step n)

-- 32. Cell count at step k
theorem small_obj_cellcount (n k : Nat) :
    (SmallObjIteration.mk_simple n).cellCount k = k := rfl

noncomputable def small_obj_cellcount_path (n k : Nat) :
    Path ((SmallObjIteration.mk_simple n).cellCount k) k :=
  Path.stepChain (small_obj_cellcount n k)

-- 33. Cell count at zero
theorem small_obj_cellcount_zero (n : Nat) :
    (SmallObjIteration.mk_simple n).cellCount 0 = 0 :=
  small_obj_cellcount n 0

noncomputable def small_obj_cellcount_zero_path (n : Nat) :
    Path ((SmallObjIteration.mk_simple n).cellCount 0) 0 :=
  Path.stepChain (small_obj_cellcount_zero n)

-- 34. Cumulative at zero
theorem small_obj_cumul_zero (n : Nat) :
    (SmallObjIteration.mk_simple n).cumulative 0 = 0 := by
  simp [SmallObjIteration.mk_simple]

noncomputable def small_obj_cumul_zero_path (n : Nat) :
    Path ((SmallObjIteration.mk_simple n).cumulative 0) 0 :=
  Path.stepChain (small_obj_cumul_zero n)

-- 35. Cumulative at one
theorem small_obj_cumul_one (n : Nat) :
    (SmallObjIteration.mk_simple n).cumulative 1 = 1 := by
  simp [SmallObjIteration.mk_simple]

noncomputable def small_obj_cumul_one_path (n : Nat) :
    Path ((SmallObjIteration.mk_simple n).cumulative 1) 1 :=
  Path.stepChain (small_obj_cumul_one n)

-- ============================================================================
-- § 14. Simplicial model category
-- ============================================================================

/-- Three functions of two numbers with `map (a ⊗ b) c = map a (c ^ b)`: the shape of the
tensor-hom adjunction of a simplicial model category, for numbers.  It is not an enrichment of a
category. -/
structure SimplicialEnrichment where
  mappingSpace : Nat → Nat → Nat
  tensorObj : Nat → Nat → Nat
  cotensorObj : Nat → Nat → Nat
  tensor_hom_adj : ∀ a b c, mappingSpace (tensorObj a b) c =
                             mappingSpace a (cotensorObj b c)

-- 36. Tensor-hom adjunction
theorem simplicial_adj (se : SimplicialEnrichment) (a b c : Nat) :
    se.mappingSpace (se.tensorObj a b) c = se.mappingSpace a (se.cotensorObj b c) :=
  se.tensor_hom_adj a b c

noncomputable def simplicial_adj_path (se : SimplicialEnrichment) (a b c : Nat) :
    Path (se.mappingSpace (se.tensorObj a b) c)
         (se.mappingSpace a (se.cotensorObj b c)) :=
  Path.stepChain (se.tensor_hom_adj a b c)

-- 37. Constant mapping space
noncomputable def SimplicialEnrichment.const (v : Nat) : SimplicialEnrichment :=
  { mappingSpace := fun _ _ => v,
    tensorObj := fun _ _ => 0,
    cotensorObj := fun _ _ => 0,
    tensor_hom_adj := fun _ _ _ => rfl }

theorem simplicial_const_map (v a b : Nat) :
    (SimplicialEnrichment.const v).mappingSpace a b = v := rfl

noncomputable def simplicial_const_map_path (v a b : Nat) :
    Path ((SimplicialEnrichment.const v).mappingSpace a b) v :=
  Path.stepChain (simplicial_const_map v a b)

-- 38. Constant tensor is zero
theorem simplicial_const_tensor (v a b : Nat) :
    (SimplicialEnrichment.const v).tensorObj a b = 0 := rfl

noncomputable def simplicial_const_tensor_path (v a b : Nat) :
    Path ((SimplicialEnrichment.const v).tensorObj a b) 0 :=
  Path.stepChain (simplicial_const_tensor v a b)

-- 39. Constant cotensor is zero
theorem simplicial_const_cotensor (v a b : Nat) :
    (SimplicialEnrichment.const v).cotensorObj a b = 0 := rfl

noncomputable def simplicial_const_cotensor_path (v a b : Nat) :
    Path ((SimplicialEnrichment.const v).cotensorObj a b) 0 :=
  Path.stepChain (simplicial_const_cotensor v a b)

-- ============================================================================
-- § 15. Cylinder and path objects
-- ============================================================================

-- 40. Cylinder projection-inclusion (i_0)
theorem cyl_proj_incl0 {mc : ModelCat.{u}} (c : CylinderObj mc) :
    mc.cat.comp c.incl0 c.proj = mc.cat.id c.obj := c.proj_incl0

noncomputable def cyl_proj_incl0_path {mc : ModelCat.{u}} (c : CylinderObj mc) :
    Path (mc.cat.comp c.incl0 c.proj) (mc.cat.id c.obj) :=
  Path.stepChain c.proj_incl0

-- 41. Cylinder projection-inclusion (i_1)
theorem cyl_proj_incl1 {mc : ModelCat.{u}} (c : CylinderObj mc) :
    mc.cat.comp c.incl1 c.proj = mc.cat.id c.obj := c.proj_incl1

noncomputable def cyl_proj_incl1_path {mc : ModelCat.{u}} (c : CylinderObj mc) :
    Path (mc.cat.comp c.incl1 c.proj) (mc.cat.id c.obj) :=
  Path.stepChain c.proj_incl1

-- 42. Both inclusions agree after projection
theorem cyl_incl_agree {mc : ModelCat.{u}} (c : CylinderObj mc) :
    mc.cat.comp c.incl0 c.proj = mc.cat.comp c.incl1 c.proj := by
  rw [c.proj_incl0, c.proj_incl1]

noncomputable def cyl_incl_agree_path {mc : ModelCat.{u}} (c : CylinderObj mc) :
    Path (mc.cat.comp c.incl0 c.proj) (mc.cat.comp c.incl1 c.proj) :=
  Path.stepChain (cyl_incl_agree c)

-- ============================================================================
-- § 16. Path object data
-- ============================================================================

/-- Path object (dual to cylinder): two maps out of it with a weak equivalence as common
section.  That the two maps form a fibration into the product isn't asked for. -/
structure PathObj (mc : ModelCat.{u}) where
  obj : mc.cat.Obj
  pathObj : mc.cat.Obj
  ev0 : mc.cat.Hom pathObj obj
  ev1 : mc.cat.Hom pathObj obj
  diag : mc.cat.Hom obj pathObj
  ev0_diag : mc.cat.comp diag ev0 = mc.cat.id obj
  ev1_diag : mc.cat.comp diag ev1 = mc.cat.id obj
  diag_weq : mc.isWeq diag

/-- The object itself as a path object. -/
def PathObj.constant (mc : ModelCat.{u}) (a : mc.cat.Obj) : PathObj mc where
  obj := a
  pathObj := a
  ev0 := mc.cat.id a
  ev1 := mc.cat.id a
  diag := mc.cat.id a
  ev0_diag := mc.cat.id_comp _
  ev1_diag := mc.cat.id_comp _
  diag_weq := model_id_weq mc a

/-- Both evaluations are weak equivalences. -/
theorem PathObj.ev_weq {mc : ModelCat.{u}} (po : PathObj mc) :
    mc.isWeq po.ev0 ∧ mc.isWeq po.ev1 :=
  ⟨mc.weq_cancel_left _ _ po.diag_weq (po.ev0_diag ▸ model_id_weq mc po.obj),
    mc.weq_cancel_left _ _ po.diag_weq (po.ev1_diag ▸ model_id_weq mc po.obj)⟩

-- 43. Path object evaluation (ev_0 ∘ diag = id)
theorem pathobj_ev0_diag {mc : ModelCat.{u}} (po : PathObj mc) :
    mc.cat.comp po.diag po.ev0 = mc.cat.id po.obj := po.ev0_diag

noncomputable def pathobj_ev0_diag_path {mc : ModelCat.{u}} (po : PathObj mc) :
    Path (mc.cat.comp po.diag po.ev0) (mc.cat.id po.obj) :=
  Path.stepChain po.ev0_diag

-- 44. Path object evaluation (ev_1 ∘ diag = id)
theorem pathobj_ev1_diag {mc : ModelCat.{u}} (po : PathObj mc) :
    mc.cat.comp po.diag po.ev1 = mc.cat.id po.obj := po.ev1_diag

noncomputable def pathobj_ev1_diag_path {mc : ModelCat.{u}} (po : PathObj mc) :
    Path (mc.cat.comp po.diag po.ev1) (mc.cat.id po.obj) :=
  Path.stepChain po.ev1_diag

-- 45. Both evaluations agree after diagonal
theorem pathobj_ev_agree {mc : ModelCat.{u}} (po : PathObj mc) :
    mc.cat.comp po.diag po.ev0 = mc.cat.comp po.diag po.ev1 := by
  rw [po.ev0_diag, po.ev1_diag]

noncomputable def pathobj_ev_agree_path {mc : ModelCat.{u}} (po : PathObj mc) :
    Path (mc.cat.comp po.diag po.ev0) (mc.cat.comp po.diag po.ev1) :=
  Path.stepChain (pathobj_ev_agree po)

-- ============================================================================
-- § 17. Composition and symmetry paths
-- ============================================================================

-- 46. Trans chain: trivFib implies fib then weq
noncomputable def trivFib_fib_weq_chain (mc : ModelCat.{u}) {a b : mc.cat.Obj}
    (f : mc.cat.Hom a b) (h : mc.isTrivFib f) :
    Path (mc.isFib f) (mc.isWeq f) :=
  Path.trans (trivFib_is_fib_path mc f h) (Path.symm (trivFib_is_weq_path mc f h))

-- 47. Symmetry: from a map to its double transpose
noncomputable def quillen_adj_sym_path {mc : ModelCat.{u}} {nc : ModelCat.{v}}
    (qp : QuillenPair mc nc) {a : mc.cat.Obj} {x : nc.cat.Obj}
    (f : nc.cat.Hom (qp.leftVal a) x) :
    Path f (qp.untranspose (qp.transpose f)) :=
  Path.symm (quillen_adj_path qp f)

-- 48. congrArg through composition with a further map
noncomputable def two_of_three_succ_path {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    {d : mc.cat.Obj} (h : mc.cat.Hom tot.target d) :
    Path (mc.cat.comp tot.gfVal h) (mc.cat.comp (mc.cat.comp tot.fVal tot.gVal) h) :=
  Path.congrArg (fun k => mc.cat.comp k h) (two_of_three_compose_path tot)

-- 49. Transport along derived functor equality
noncomputable def transport_derived {mc : ModelCat.{u}} {D : SmallCatData.{v}}
    (df : DerivedFunctor mc D) (n : mc.cat.Obj)
    (E : D.Obj → Type) (x : E (df.derived n)) :
    E (df.original (df.cofibrant_replacement n)) :=
  Path.transport (derived_eq_orig_path df n) x

-- 50.
/-- Arithmetic only. -/
noncomputable def homotopy_double_zero_path : Path (0 + 0) 0 :=
  Path.stepChain (homotopy_zero_left 0)

-- ============================================================================
-- § 18. Nat arithmetic, with no relation to model categories
-- ============================================================================

-- 51. Double addition associativity
theorem double_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by omega

noncomputable def double_add_assoc_path (a b c : Nat) :
    Path ((a + b) + c) (a + (b + c)) :=
  Path.stepChain (double_add_assoc a b c)

-- 52. Multiplication by 2
theorem mul_two_eq_add (n : Nat) : n * 2 = n + n := by omega

noncomputable def mul_two_eq_add_path (n : Nat) : Path (n * 2) (n + n) :=
  Path.stepChain (mul_two_eq_add n)

-- 53. Removing two trailing zero summands preserves a natural number.
theorem triple_zero (n : Nat) : n + 0 + 0 = n := by omega

noncomputable def triple_zero_path (n : Nat) : Path (n + 0 + 0) n :=
  Path.stepChain (triple_zero n)

-- 54. Add self is mul 2
theorem add_self_mul2 (n : Nat) : n + n = 2 * n := by omega

noncomputable def add_self_mul2_path (n : Nat) : Path (n + n) (2 * n) :=
  Path.stepChain (add_self_mul2 n)

-- 55. MorphType decidable equality witness
theorem morphtype_weq_ne_fib : MorphType.weq ≠ MorphType.fib := by
  intro h; cases h

theorem morphtype_cof_ne_fib : MorphType.cof ≠ MorphType.fib := by
  intro h; cases h

theorem morphtype_weq_ne_cof : MorphType.weq ≠ MorphType.cof := by
  intro h; cases h

-- 56. The square of a filler commutes
/-- `top · p = (i · lift) · p = i · (lift · p) = i · bottom`. -/
noncomputable def lift_upper_lower_chain {C : SmallCatData.{u}} (ld : LiftData C) :
    Path (C.comp ld.top ld.p) (C.comp ld.i ld.bottom) :=
  Path.trans (Path.congrArg (fun k => C.comp k ld.p) (Path.stepChain ld.upper_comm.symm))
    (Path.trans (Path.stepChain (C.comp_assoc ld.i ld.lift ld.p))
      (Path.congrArg (C.comp ld.i) (Path.stepChain ld.lower_comm)))

-- 57. CofGen commutativity
theorem cofgen_comm (cg : CofGenData) :
    cg.genCofCard + cg.genTrivCofCard = cg.genTrivCofCard + cg.genCofCard := by omega

noncomputable def cofgen_comm_path (cg : CofGenData) :
    Path (cg.genCofCard + cg.genTrivCofCard) (cg.genTrivCofCard + cg.genCofCard) :=
  Path.stepChain (cofgen_comm cg)

-- 58. CofGen total via commutativity path chain
noncomputable def cofgen_total_comm_path (cg : CofGenData) :
    Path cg.totalCard (cg.genTrivCofCard + cg.genCofCard) :=
  Path.trans (cofgen_total_path cg) (cofgen_comm_path cg)

-- 59.
/-- Arithmetic only. -/
theorem homotopy_trans_arith (a b c : Nat) :
    (a + b) + (b + c) = a + (2 * b + c) := by omega

noncomputable def homotopy_trans_arith_path (a b c : Nat) :
    Path ((a + b) + (b + c)) (a + (2 * b + c)) :=
  Path.stepChain (homotopy_trans_arith a b c)

end ModelCategoryDeep
end Algebra
end Path
end ComputationalPaths
