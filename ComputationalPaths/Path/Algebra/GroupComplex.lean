/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Complexes of abelian groups in all integer degrees

Chain complexes, their homology, quasi-isomorphisms, mapping cones, the shift by any integer, and
the complex with `ℤ` in one degree.

## Main results

- `GroupComplex`, `GroupComplex.Homology`, `GroupComplexMap.IsQuasiIso`: complexes of abelian
  groups, their homology, and quasi-isomorphisms
- `mappingCone_acyclic_iff`: a map is a quasi-isomorphism exactly when its mapping cone has no
  homology
- `GroupComplex.shift`, `GroupComplexMap.isQuasiIso_shift_iff`: the shift by `k`, and that it keeps
  and reflects quasi-isomorphisms
- `GroupComplex.single_homology_eq_zero`, `GroupComplex.single_homology_ne_zero`: the complex with
  `ℤ` in degree `k` has homology in degree `k` and nowhere else

The names are in the namespace `DerivedCategoriesDeep`, where the first part of this file comes
from. Duality for these complexes is in `ComputationalPaths.Path.Algebra.GrothendieckDuality`.

## Reference

- Weibel, "An Introduction to Homological Algebra", Sections 1.1, 1.2 and 1.5
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace DerivedCategoriesDeep

universe u

/-! ## Complexes of abelian groups -/

/-- A chain complex of abelian groups in all integer degrees. -/
structure GroupComplex where
  /-- The term of degree `n`. -/
  obj : Int → Type u
  [grp : ∀ n, AddCommGroup (obj n)]
  /-- The differential. -/
  diff : (n : Int) → obj n →+ obj (n - 1)
  diff_sq : ∀ n (x : obj n), diff (n - 1) (diff n x) = 0

attribute [instance] GroupComplex.grp

namespace GroupComplex

variable (C : GroupComplex.{u})

/-- `y` is the image of some `x` in degree `m = n + 1`. The equation is written `m - 1 =
n`, to match the type of the differential. -/
def IsBoundary (n : Int) (y : C.obj n) : Prop :=
  ∃ (m : Int) (h : m - 1 = n) (x : C.obj m), h ▸ C.diff m x = y

theorem isBoundary_diff (m : Int) (x : C.obj m) : C.IsBoundary (m - 1) (C.diff m x) :=
  ⟨m, rfl, x, rfl⟩

/-- In degree `m - 1` the boundaries are the image of the differential from degree `m`. -/
theorem isBoundary_iff (m : Int) (y : C.obj (m - 1)) :
    C.IsBoundary (m - 1) y ↔ ∃ x, C.diff m x = y := by
  refine ⟨fun ⟨m', h, x, hx⟩ => ?_, fun ⟨x, hx⟩ => hx ▸ C.isBoundary_diff m x⟩
  obtain rfl : m' = m := by omega
  exact ⟨x, hx⟩

theorem IsBoundary.diff_eq_zero {C : GroupComplex.{u}} {n : Int} {y : C.obj n}
    (h : C.IsBoundary n y) : C.diff n y = 0 := by
  obtain ⟨m, rfl, x, rfl⟩ := h
  exact C.diff_sq m x

/-- The cycles of degree `n`. -/
def cycles (n : Int) : AddSubgroup (C.obj n) := (C.diff n).ker

/-- The boundaries, as a subgroup of the cycles. -/
def boundaries (n : Int) : AddSubgroup (C.cycles n) where
  carrier := {x | C.IsBoundary n x.1}
  zero_mem' := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    exact (C.isBoundary_iff m 0).2 ⟨0, map_zero _⟩
  add_mem' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    obtain ⟨a, rfl⟩ := (C.isBoundary_iff m x).1 h1
    obtain ⟨b, rfl⟩ := (C.isBoundary_iff m y).1 h2
    exact (C.isBoundary_iff m _).2 ⟨a + b, map_add _ a b⟩
  neg_mem' := by
    rintro ⟨x, hx⟩ h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    obtain ⟨a, rfl⟩ := (C.isBoundary_iff m x).1 h1
    exact (C.isBoundary_iff m _).2 ⟨-a, map_neg _ a⟩

/-- Homology: cycles modulo boundaries. -/
abbrev Homology (n : Int) : Type u := C.cycles n ⧸ C.boundaries n

/-- The class of a cycle. -/
def homologyClass (n : Int) (x : C.obj n) (hx : C.diff n x = 0) : C.Homology n :=
  QuotientAddGroup.mk ⟨x, hx⟩

theorem homologyClass_eq_zero_iff (n : Int) (x : C.obj n) (hx : C.diff n x = 0) :
    C.homologyClass n x hx = 0 ↔ C.IsBoundary n x :=
  QuotientAddGroup.eq_zero_iff _

/-- All homology is zero. -/
def Acyclic : Prop := ∀ n (z : C.Homology n), z = 0

/-- A complex has no homology exactly when every cycle is a boundary. -/
theorem acyclic_iff : C.Acyclic ↔ ∀ n x, C.diff n x = 0 → C.IsBoundary n x := by
  refine ⟨fun h n x hx => (C.homologyClass_eq_zero_iff n x hx).1 (h n _), fun h n z => ?_⟩
  induction z using QuotientAddGroup.induction_on with
  | H x => exact (C.homologyClass_eq_zero_iff n x.1 x.2).2 (h n x.1 x.2)

end GroupComplex

/-- Homomorphisms in every degree that commute with the differentials. -/
structure GroupComplexMap (C D : GroupComplex.{u}) where
  /-- The homomorphism in degree `n`. -/
  map : (n : Int) → C.obj n →+ D.obj n
  comm : ∀ n (x : C.obj n), map (n - 1) (C.diff n x) = D.diff n (map n x)

namespace GroupComplexMap

variable {C D E : GroupComplex.{u}}

/-- The identity. -/
def id (C : GroupComplex.{u}) : GroupComplexMap C C where
  map := fun n => AddMonoidHom.id (C.obj n)
  comm := fun _ _ => rfl

/-- First `f`, then `g`. -/
def comp (f : GroupComplexMap C D) (g : GroupComplexMap D E) : GroupComplexMap C E where
  map := fun n => (g.map n).comp (f.map n)
  comm := fun n x => by
    show g.map (n - 1) (f.map (n - 1) (C.diff n x)) = E.diff n (g.map n (f.map n x))
    rw [f.comm, g.comm]

variable (f : GroupComplexMap C D)

theorem map_cycle {n : Int} {x : C.obj n} (hx : C.diff n x = 0) : D.diff n (f.map n x) = 0 := by
  rw [← f.comm, hx, map_zero]

theorem map_boundary {n : Int} {x : C.obj n} (hx : C.IsBoundary n x) :
    D.IsBoundary n (f.map n x) := by
  obtain ⟨m, rfl, y, rfl⟩ := hx
  exact ⟨m, rfl, f.map m y, (f.comm m y).symm⟩

/-- The map on homology. -/
def homologyMap (n : Int) : C.Homology n →+ D.Homology n :=
  QuotientAddGroup.map (C.boundaries n) (D.boundaries n)
    (((f.map n).comp (C.cycles n).subtype).codRestrict (D.cycles n) fun x => f.map_cycle x.2)
    fun _ hx => f.map_boundary hx

theorem homologyMap_class (n : Int) (x : C.obj n) (hx : C.diff n x = 0) :
    f.homologyMap n (C.homologyClass n x hx) =
      D.homologyClass n (f.map n x) (f.map_cycle hx) := rfl

theorem homologyMap_id (n : Int) (z : C.Homology n) : (id C).homologyMap n z = z := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

theorem homologyMap_comp (g : GroupComplexMap D E) (n : Int) (z : C.Homology n) :
    (f.comp g).homologyMap n z = g.homologyMap n (f.homologyMap n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

/-- A quasi-isomorphism: the maps on homology are bijective in every degree. -/
def IsQuasiIso : Prop := ∀ n, Function.Bijective (f.homologyMap n)

theorem isQuasiIso_id (C : GroupComplex.{u}) : (id C).IsQuasiIso := fun n =>
  ⟨fun x y h => by rwa [homologyMap_id, homologyMap_id] at h, fun z => ⟨z, homologyMap_id n z⟩⟩

theorem IsQuasiIso.comp {f : GroupComplexMap C D} {g : GroupComplexMap D E}
    (hf : f.IsQuasiIso) (hg : g.IsQuasiIso) : (f.comp g).IsQuasiIso := fun n => by
  have h : ⇑((f.comp g).homologyMap n) = g.homologyMap n ∘ f.homologyMap n :=
    funext (homologyMap_comp f g n)
  rw [h]
  exact (hg n).comp (hf n)

/-- The two halves of being a quasi-isomorphism, in terms of cycles. -/
theorem isQuasiIso_iff : f.IsQuasiIso ↔
    (∀ n x, C.diff n x = 0 → D.IsBoundary n (f.map n x) → C.IsBoundary n x) ∧
      ∀ n y, D.diff n y = 0 → ∃ x, C.diff n x = 0 ∧ D.IsBoundary n (y - f.map n x) := by
  constructor
  · intro h
    refine ⟨fun n x hx hb => ?_, fun n y hy => ?_⟩
    · refine (C.homologyClass_eq_zero_iff n x hx).1 ((h n).1 ?_)
      rw [homologyMap_class, map_zero]
      exact (D.homologyClass_eq_zero_iff n _ _).2 hb
    · obtain ⟨z, hz⟩ := (h n).2 (D.homologyClass n y hy)
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        refine ⟨x.1, x.2, ?_⟩
        have h1 := QuotientAddGroup.eq.1 hz
        have h2 : D.IsBoundary n (-(f.map n x.1) + y) := h1
        rwa [neg_add_eq_sub] at h2
  · rintro ⟨h1, h2⟩ n
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · induction z using QuotientAddGroup.induction_on with
      | H x =>
        exact (C.homologyClass_eq_zero_iff n x.1 x.2).2
          (h1 n x.1 x.2 ((D.homologyClass_eq_zero_iff n _ (f.map_cycle x.2)).1 hz))
    · induction z using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨x, hx, hb⟩ := h2 n y.1 y.2
        refine ⟨C.homologyClass n x hx, QuotientAddGroup.eq.2 ?_⟩
        have h3 : D.IsBoundary n (-(f.map n x) + y.1) := by rwa [neg_add_eq_sub]
        exact h3

end GroupComplexMap

/-! ## The mapping cone -/

/-- The mapping cone: `Cₙ₋₁ × Dₙ` in degree `n`, with `d(x, y) = (-dx, dy + f x)`. -/
def mappingCone {C D : GroupComplex.{u}} (f : GroupComplexMap C D) : GroupComplex.{u} where
  obj := fun n => C.obj (n - 1) × D.obj n
  diff := fun n => (-((C.diff (n - 1)).comp (AddMonoidHom.fst _ _))).prod
    ((D.diff n).comp (AddMonoidHom.snd _ _) + (f.map (n - 1)).comp (AddMonoidHom.fst _ _))
  diff_sq := fun n ⟨x, y⟩ => by
    refine Prod.ext ?_ ?_
    · show -C.diff (n - 1 - 1) (-C.diff (n - 1) x) = 0
      rw [map_neg, neg_neg, C.diff_sq]
    · show D.diff (n - 1) (D.diff n y + f.map (n - 1) x) + f.map (n - 1 - 1) (-C.diff (n - 1) x) = 0
      rw [map_add, D.diff_sq, zero_add, map_neg, f.comm, add_neg_cancel]

theorem mappingCone_diff {C D : GroupComplex.{u}} (f : GroupComplexMap C D) (n : Int)
    (x : C.obj (n - 1)) (y : D.obj n) :
    (mappingCone f).diff n (x, y) = (-C.diff (n - 1) x, D.diff n y + f.map (n - 1) x) := rfl

/-- A chain map is a quasi-isomorphism exactly when its mapping cone has no homology. -/
theorem mappingCone_acyclic_iff {C D : GroupComplex.{u}} (f : GroupComplexMap C D) :
    (mappingCone f).Acyclic ↔ f.IsQuasiIso := by
  rw [GroupComplex.acyclic_iff, f.isQuasiIso_iff]
  constructor
  · intro h
    refine ⟨fun n x hx hb => ?_, fun n y hy => ?_⟩
    · obtain ⟨m, rfl, y, hy⟩ := hb
      have hy' : D.diff m y = f.map (m - 1) x := hy
      obtain ⟨m', rfl, ⟨a, b⟩, hab⟩ := h m (x, -y) (by
        rw [mappingCone_diff, map_neg, hy', neg_add_cancel, hx, neg_zero]
        rfl)
      have h1 : -C.diff (m' - 1) a = x := _root_.congrArg Prod.fst hab
      exact ⟨m' - 1, rfl, -a, by rw [← h1]; exact map_neg _ a⟩
    · obtain ⟨m, rfl, ⟨a, b⟩, hab⟩ := h n (0, y) (by
        rw [mappingCone_diff, hy, map_zero, map_zero, neg_zero, add_zero]
        rfl)
      have h1 : -C.diff (m - 1) a = 0 := _root_.congrArg Prod.fst hab
      have h2 : D.diff m b + f.map (m - 1) a = y := _root_.congrArg Prod.snd hab
      refine ⟨a, neg_eq_zero.1 h1, ?_⟩
      rw [← h2, add_sub_cancel_right]
      exact D.isBoundary_diff m b
  · rintro ⟨h1, h2⟩ n ⟨x, y⟩ hxy
    have hx : C.diff (n - 1) x = 0 := neg_eq_zero.1 (_root_.congrArg Prod.fst hxy)
    have hy : D.diff n y + f.map (n - 1) x = 0 := _root_.congrArg Prod.snd hxy
    obtain ⟨a, ha⟩ := (C.isBoundary_iff n x).1 (h1 (n - 1) x hx
      ⟨n, rfl, -y, (map_neg _ y).trans (neg_eq_of_add_eq_zero_right hy)⟩)
    obtain ⟨c, hc, hb⟩ := h2 n (y + f.map n a) (by rw [map_add, ← f.comm, ha, hy])
    obtain ⟨m, rfl, b, hb'⟩ := hb
    have hb'' : D.diff m b = y + f.map (m - 1) a - f.map (m - 1) c := hb'
    refine ⟨m, rfl, (c - a, b), ?_⟩
    show (mappingCone f).diff m (c - a, b) = (x, y)
    rw [mappingCone_diff, map_sub, map_sub, hc, ha, hb'', zero_sub, neg_neg]
    refine Prod.ext rfl ?_
    show y + f.map (m - 1) a - f.map (m - 1) c + (f.map (m - 1) c - f.map (m - 1) a) = y
    abel

/-- The mapping cone of the identity has no homology. -/
theorem mappingCone_id_acyclic (C : GroupComplex.{u}) :
    (mappingCone (GroupComplexMap.id C)).Acyclic :=
  (mappingCone_acyclic_iff _).2 (GroupComplexMap.isQuasiIso_id C)

/-! ## Laws of composition -/

namespace GroupComplexMap

variable {B C D E : GroupComplex.{u}}

@[ext] theorem ext {f g : GroupComplexMap C D} (h : ∀ n x, f.map n x = g.map n x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := funext fun n => AddMonoidHom.ext (h n)
  rfl

theorem id_comp (f : GroupComplexMap C D) : (id C).comp f = f := rfl

theorem comp_id (f : GroupComplexMap C D) : f.comp (id D) = f := rfl

theorem comp_assoc (f : GroupComplexMap B C) (g : GroupComplexMap C D) (h : GroupComplexMap D E) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- The square of a map of complexes and the differentials, as a path. -/
noncomputable def commPath (f : GroupComplexMap C D) (n : Int) (x : C.obj n) :
    Path (f.map (n - 1) (C.diff n x)) (D.diff n (f.map n x)) :=
  Path.stepChain (f.comm n x)

end GroupComplexMap

/-! ## Terms whose degrees are equal -/

namespace GroupComplex

variable (C : GroupComplex.{u})

/-- The identity between two terms whose degrees are equal. -/
def castDeg {m n : Int} (h : m = n) : C.obj m ≃+ C.obj n := h ▸ AddEquiv.refl (C.obj m)

@[simp] theorem castDeg_rfl {n : Int} (h : n = n) (x : C.obj n) : C.castDeg h x = x := rfl

@[simp] theorem castDeg_castDeg {l m n : Int} (h : l = m) (h' : m = n) (x : C.obj l) :
    C.castDeg h' (C.castDeg h x) = C.castDeg (h.trans h') x := by
  subst h; subst h'; rfl

theorem diff_castDeg {m n : Int} (h : m = n) (x : C.obj m) :
    C.diff n (C.castDeg h x) = C.castDeg (_root_.congrArg (· - 1) h) (C.diff m x) := by
  subst h; rfl

theorem isBoundary_castDeg {m n : Int} (h : m = n) (x : C.obj m) :
    C.IsBoundary n (C.castDeg h x) ↔ C.IsBoundary m x := by
  subst h; rfl

end GroupComplex

theorem GroupComplexMap.map_castDeg {C D : GroupComplex.{u}} (f : GroupComplexMap C D) {m n : Int}
    (h : m = n) (x : C.obj m) : f.map n (C.castDeg h x) = D.castDeg h (f.map m x) := by
  subst h; rfl

/-! ## The shift -/

/-- The sign `(-1)ᵏ`. -/
def shiftSign (k : Int) : Int := (k.negOnePow : ℤˣ)

theorem shiftSign_mul_self (k : Int) : shiftSign k * shiftSign k = 1 := by
  rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [shiftSign, h]

theorem shiftSign_neg (k : Int) : shiftSign (-k) = shiftSign k := by
  simp [shiftSign, Int.negOnePow_neg]

theorem shiftSign_smul_eq_zero {A : Type u} [AddCommGroup A] (k : Int) (x : A) :
    shiftSign k • x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩
  rw [← one_smul Int x, ← shiftSign_mul_self k, mul_smul, h, smul_zero]

namespace GroupComplex

/-- The shift by `k`: `Cₙ₋ₖ` in degree `n`, with the differential `(-1)ᵏ d`. Weibel (1.2.8) writes
`C[-k]` for it. -/
def shift (k : Int) (C : GroupComplex.{u}) : GroupComplex.{u} where
  obj := fun n => C.obj (n - k)
  diff := fun n =>
    ((C.castDeg (show n - k - 1 = n - 1 - k by omega)).toAddMonoidHom.comp
      (shiftSign k • C.diff (n - k)))
  diff_sq := fun n x => by
    show C.castDeg _ (shiftSign k • C.diff (n - 1 - k)
      (C.castDeg _ (shiftSign k • C.diff (n - k) x))) = 0
    rw [diff_castDeg, map_zsmul (C.diff (n - k - 1)), C.diff_sq, smul_zero, map_zero, smul_zero,
      map_zero]

theorem shift_diff (k : Int) (C : GroupComplex.{u}) (n : Int) (x : C.obj (n - k)) :
    (C.shift k).diff n x =
      C.castDeg (show n - k - 1 = n - 1 - k by omega) (shiftSign k • C.diff (n - k) x) := rfl

theorem shift_castDeg (k : Int) (C : GroupComplex.{u}) {m n : Int} (h : m = n)
    (x : C.obj (m - k)) :
    (C.shift k).castDeg h x = C.castDeg (_root_.congrArg (· - k) h) x := by
  subst h; rfl

/-- The differential of a complex that is shifted by `-k` and then by `k`, or the other way. The
two signs cancel. -/
theorem shift_shift_diff {j k : Int} (hjk : j = -k) (C : GroupComplex.{u}) (n : Int)
    (x : C.obj (n - k - j)) :
    ((C.shift j).shift k).diff n x =
      C.castDeg (show n - k - j - 1 = n - 1 - k - j by omega) (C.diff (n - k - j) x) := by
  have h1 : ((C.shift j).shift k).diff n x = (C.shift j).castDeg _
      (shiftSign k • (C.shift j).diff (n - k) x) := shift_diff k (C.shift j) n x
  have h2 : shiftSign k • (C.shift j).diff (n - k) x =
      C.castDeg (show n - k - j - 1 = n - k - 1 - j by omega) (C.diff (n - k - j) x) := by
    refine (map_zsmul (C.castDeg _) (shiftSign k)
      (shiftSign j • C.diff (n - k - j) x)).symm.trans ?_
    have hs : shiftSign k * shiftSign j = 1 := by
      rw [hjk, shiftSign_neg, shiftSign_mul_self]
    rw [← mul_smul, hs, one_smul]
  rw [h1, h2]
  exact (C.shift_castDeg j _ _).trans (C.castDeg_castDeg _ _ _)

/-- The cycles of the shift in degree `n` are those of `C` in degree `n - k`. -/
theorem shift_diff_eq_zero_iff (k : Int) (C : GroupComplex.{u}) (n : Int) (x : C.obj (n - k)) :
    (C.shift k).diff n x = 0 ↔ C.diff (n - k) x = 0 := by
  rw [shift_diff]
  exact (map_eq_zero_iff _ (C.castDeg _).injective).trans (shiftSign_smul_eq_zero k _)

/-- The same for boundaries. -/
theorem shift_isBoundary_iff (k : Int) (C : GroupComplex.{u}) (n : Int) (y : C.obj (n - k)) :
    (C.shift k).IsBoundary n y ↔ C.IsBoundary (n - k) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
  have h : m - k - 1 = m - 1 - k := by omega
  refine ((C.shift k).isBoundary_iff m y).trans ?_
  obtain ⟨z, rfl⟩ := (C.castDeg h).surjective y
  refine Iff.trans ?_ (C.isBoundary_castDeg h z).symm
  refine Iff.trans ?_ (C.isBoundary_iff (m - k) z).symm
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨shiftSign k • x, (map_zsmul _ _ _).trans ((C.castDeg h).injective hx)⟩
  · rintro ⟨x, rfl⟩
    refine ⟨shiftSign k • x, ?_⟩
    refine _root_.congrArg (C.castDeg h) ?_
    show shiftSign k • C.diff (m - k) (shiftSign k • x) = _
    rw [map_zsmul, ← mul_smul, shiftSign_mul_self, one_smul]

end GroupComplex

namespace GroupComplexMap

variable {C D E : GroupComplex.{u}}

/-- The shift of a map. -/
def shift (k : Int) (f : GroupComplexMap C D) : GroupComplexMap (C.shift k) (D.shift k) where
  map := fun n => f.map (n - k)
  comm := fun n x => by
    show f.map (n - 1 - k) (C.castDeg _ (shiftSign k • C.diff (n - k) x)) =
      D.castDeg _ (shiftSign k • D.diff (n - k) (f.map (n - k) x))
    rw [f.map_castDeg, map_zsmul]
    exact _root_.congrArg (fun y => D.castDeg _ (shiftSign k • y)) (f.comm (n - k) x)

/-- The shift keeps and reflects quasi-isomorphisms. -/
theorem isQuasiIso_shift_iff (k : Int) (f : GroupComplexMap C D) :
    (f.shift k).IsQuasiIso ↔ f.IsQuasiIso := by
  rw [isQuasiIso_iff, isQuasiIso_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro n x hx hb
      obtain ⟨m, rfl⟩ : ∃ m, n = m - k := ⟨n + k, by omega⟩
      exact (C.shift_isBoundary_iff k m x).1 (h1 m x ((C.shift_diff_eq_zero_iff k m x).2 hx)
        ((D.shift_isBoundary_iff k m _).2 hb))
    · intro n y hy
      obtain ⟨m, rfl⟩ : ∃ m, n = m - k := ⟨n + k, by omega⟩
      obtain ⟨x, hx, hb⟩ := h2 m y ((D.shift_diff_eq_zero_iff k m y).2 hy)
      exact ⟨x, (C.shift_diff_eq_zero_iff k m x).1 hx, (D.shift_isBoundary_iff k m _).1 hb⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro n x hx hb
      exact (C.shift_isBoundary_iff k n x).2 (h1 (n - k) x ((C.shift_diff_eq_zero_iff k n x).1 hx)
        ((D.shift_isBoundary_iff k n _).1 hb))
    · intro n y hy
      obtain ⟨x, hx, hb⟩ := h2 (n - k) y ((D.shift_diff_eq_zero_iff k n y).1 hy)
      exact ⟨x, (C.shift_diff_eq_zero_iff k n x).2 hx, (D.shift_isBoundary_iff k n _).2 hb⟩

end GroupComplexMap

/-! ## The integers in one degree -/

namespace GroupComplex

/-- `ℤ` in degree `k`, and zero in every other degree. An element of degree `n` is an integer for
each proof of `n = k`. -/
def single (k : Int) : GroupComplex.{u} where
  obj := fun n => PLift (n = k) → ULift.{u} Int
  diff := fun _ => 0
  diff_sq := fun _ _ => rfl

theorem single_eq_zero {k n : Int} (h : n ≠ k) (x : (single.{u} k).obj n) : x = 0 :=
  funext fun p => absurd p.down h

theorem single_isBoundary_iff (k n : Int) (y : (single.{u} k).obj n) :
    (single k).IsBoundary n y ↔ y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
  exact ((single k).isBoundary_iff m y).trans ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

/-- Outside the degree `k` the homology is zero. -/
theorem single_homology_eq_zero {k n : Int} (h : n ≠ k) (z : (single.{u} k).Homology n) :
    z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    exact ((single k).homologyClass_eq_zero_iff n x.1 x.2).2
      ((single_isBoundary_iff k n _).2 (single_eq_zero h _))

/-- In the degree `k` the class of 1 isn't zero. -/
theorem single_homology_ne_zero (k : Int) :
    (single.{u} k).homologyClass k (fun _ => ULift.up 1) rfl ≠ 0 := fun h => by
  have h1 := (single_isBoundary_iff k k _).1 (((single k).homologyClass_eq_zero_iff k _ _).1 h)
  have h2 : (1 : Int) = 0 := _root_.congrArg ULift.down (congrFun h1 ⟨rfl⟩)
  exact absurd h2 (by decide)

end GroupComplex

end DerivedCategoriesDeep
end Algebra
end Path
end ComputationalPaths
