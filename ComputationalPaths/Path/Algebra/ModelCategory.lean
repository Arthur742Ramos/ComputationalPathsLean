/-
# Model categories

Quillen's axioms for a model structure on a small category: weak equivalences,
fibrations and cofibrations with two-of-three, closure under retracts, the two
lifting axioms and the two factorizations.  Limits and colimits are not asked for.
Cylinders, path objects, left homotopies, Quillen pairs and derived functors on
objects are built on them.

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
- `CofibrantlyGenerated`: generating cofibrations and trivial cofibrations, by lifting

The small object argument and simplicial model categories are not here.

The declarations are in the namespace `ComputationalPaths.Path.Algebra.ModelCategoryDeep`.
-/

import ComputationalPaths.Path.Homotopy.NerveRealization
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Model structures on small categories

`ModelCat` takes the model category axioms, without limits and colimits, as fields.
From them the file proves the retract-argument characterisations
`trivFib_iff_lifts` and `fib_iff_lifts`, that identities and isomorphisms lie in all
three classes (`model_id_weq`, `iso_mem`), and that the right adjoint of a
`QuillenPair` preserves fibrations and trivial fibrations.  `ModelCat.isoModel` is
an example on any small category.
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace ModelCategoryDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.Homotopy.NerveRealization (SmallCatData SmallFunctor)

universe u v

-- ============================================================================
-- § 1. Retracts and isomorphisms
-- ============================================================================

/-- `f` is a retract of `g`. -/
def IsRetract (C : SmallCatData.{u}) {a b x y : C.Obj} (f : C.Hom a b) (g : C.Hom x y) : Prop :=
  ∃ (s : C.Hom a x) (r : C.Hom x a) (s' : C.Hom b y) (r' : C.Hom y b),
    C.comp s r = C.id a ∧ C.comp s' r' = C.id b ∧
      C.comp f s' = C.comp s g ∧ C.comp g r' = C.comp r f

/-- `f` is invertible. -/
def IsIso (C : SmallCatData.{u}) {a b : C.Obj} (f : C.Hom a b) : Prop :=
  ∃ g : C.Hom b a, C.comp f g = C.id a ∧ C.comp g f = C.id b

-- ============================================================================
-- § 2. Lifting property
-- ============================================================================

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
-- § 4. Two-of-three property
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

/-- If `f` is a weak equivalence, then the composite is one exactly if `g` is. -/
theorem two_of_three_zero_f {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hf : mc.isWeq tot.fVal) : mc.isWeq tot.gfVal = mc.isWeq tot.gVal := by
  rw [tot.compose_eq]
  exact propext ⟨mc.weq_cancel_left _ _ hf, mc.weq_comp _ _ hf⟩

/-- If `g` is a weak equivalence, then the composite is one exactly if `f` is. -/
theorem two_of_three_zero_g {mc : ModelCat.{u}} (tot : TwoOfThree mc)
    (hg : mc.isWeq tot.gVal) : mc.isWeq tot.gfVal = mc.isWeq tot.fVal := by
  rw [tot.compose_eq]
  exact propext ⟨mc.weq_cancel_right _ _ hg, fun hf => mc.weq_comp _ _ hf hg⟩

-- ============================================================================
-- § 5. Retract argument
-- ============================================================================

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

/-- An identity is a weak equivalence: it is a trivial fibration, because every map lifts against
it. -/
theorem model_id_weq (mc : ModelCat.{u}) (a : mc.cat.Obj) : mc.isWeq (mc.cat.id a) :=
  ((trivFib_iff_lifts mc (mc.cat.id a)).mpr fun i _ => iso_lifts_right i (isIso_id a)).2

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
-- § 6. Cylinder objects and homotopy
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

-- ============================================================================
-- § 7. Quillen adjunction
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

/-- The triangle identity: `F` of the unit followed by the counit is an identity. -/
theorem quillen_adj_zero (a : mc.cat.Obj) :
    nc.cat.comp (qp.leftMap (qp.transpose (nc.cat.id (qp.leftVal a))))
      (qp.untranspose (mc.cat.id (qp.rightVal (qp.leftVal a)))) = nc.cat.id (qp.leftVal a) := by
  rw [← qp.adjunction (nc.cat.comp _ _), qp.transpose_left, qp.adjunction', mc.cat.comp_id,
    qp.adjunction]

/-- The triangle identity as a path. -/
noncomputable def quillen_adj_zero_path (a : mc.cat.Obj) :
    Path (nc.cat.comp (qp.leftMap (qp.transpose (nc.cat.id (qp.leftVal a))))
      (qp.untranspose (mc.cat.id (qp.rightVal (qp.leftVal a))))) (nc.cat.id (qp.leftVal a)) :=
  Path.stepChain (quillen_adj_zero qp a)

end QuillenPaths

-- ============================================================================
-- § 8. Derived functors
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

-- ============================================================================
-- § 9. Cofibrant generation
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

-- ============================================================================
-- § 10. Path objects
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

end ModelCategoryDeep
end Algebra
end Path
end ComputationalPaths
