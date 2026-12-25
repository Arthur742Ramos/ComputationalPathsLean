/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.ByContra
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Homotopy.LocalizationHomotopy
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Localization in a category

Local objects, local equivalences, localization functors, nullification and
cellularization in an arbitrary category.

Local objects and local equivalences are defined by the usual lifting conditions: an
object `W` is local if every map of the class gives a bijection `Hom(Y, W) → Hom(X, W)`,
and a map is a local equivalence if it gives such a bijection for every local `W`.

A `BousfieldLocalization` is a localization with respect to a homology theory, where a
homology theory is here only a family of functors `Hₙ` from the category to types and the
maps inverted are those that every `Hₙ` sends to a bijection.

## Examples

On the ordered set of integers, the maps `2k → 2k + 1` have the odd integers as local
objects (`int_local_iff`) and `oddLocalization` rounds up to the next odd integer.  The
homology theory `intHomology` has the same local objects, which gives `intBousfield`.
On the ordered set `0 < 1`, every nullification at `0` sends both objects to `1`
(`two_nullification_obj`) and every cellularization at `0` sends both to `0`
(`two_cellularization_obj`).

## Key results

| Name | Statement |
|------|-----------|
| `LocalEquivalence.iso_of_local` | a local equivalence of local objects is an isomorphism |
| `LocalizationFunctor.inverts` | `L` sends the maps of the class to split monomorphisms |
| `LocalizationFunctor.unit_iso` | the unit at a local object is an isomorphism |
| `Nullification.unit_iso` | the same for nullification |
| `Cellularization.counit_iso` | the counit at a cellular object is an isomorphism |

## References

- Bousfield, "The Localization of Spaces with Respect to Homology"
- Farjoun, "Cellular Spaces, Null Spaces and Homotopy Localization"
- Hirschhorn, "Model Categories and Their Localizations"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace LocalizationTheory

universe u

/-! ## Abstract categories for localization -/

/-- A category with hom-sets and composition. -/
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ (X : Obj), Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {X Y Z W : Obj} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure Functor (C D : Category.{u}) where
  mapObj : C.Obj → D.Obj
  mapHom : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (mapObj X) (mapObj Y)
  map_id : ∀ (X : C.Obj), mapHom (C.id X) = D.id (mapObj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    mapHom (C.comp f g) = D.comp (mapHom f) (mapHom g)

/-- The identity functor. -/
noncomputable def Functor.identity (C : Category.{u}) : Functor C C where
  mapObj := _root_.id
  mapHom := _root_.id
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A natural transformation between functors. -/
structure NatTrans {C D : Category.{u}} (F G : Functor C D) where
  component : ∀ (X : C.Obj), D.Hom (F.mapObj X) (G.mapObj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.mapHom f) (component Y) = D.comp (component X) (G.mapHom f)

/-! ## Local objects -/

/-- A class of morphisms in a category. -/
structure MorphismClass (C : Category.{u}) where
  mem : ∀ {X Y : C.Obj}, C.Hom X Y → Prop

/-- An object W is S-local if every S-map f : X → Y induces a bijection
    Hom(Y, W) → Hom(X, W). -/
structure LocalObject (C : Category.{u}) (S : MorphismClass C) (W : C.Obj) : Prop where
  bijective : ∀ {X Y : C.Obj} (f : C.Hom X Y), S.mem f →
    Function.Bijective fun g : C.Hom Y W => C.comp f g

/-- Every object is local with respect to the empty class. -/
theorem localEmpty (C : Category.{u}) (W : C.Obj) :
    LocalObject C ⟨fun _ => False⟩ W where
  bijective := fun _ hf => absurd hf id

/-! ## Local equivalences -/

/-- An E-equivalence: a map that becomes an isomorphism after E-localization. -/
structure LocalEquivalence (C : Category.{u}) (S : MorphismClass C) where
  source : C.Obj
  target : C.Obj
  map : C.Hom source target
  /-- For every S-local object W, precomposition with map is a bijection. -/
  local_bijection : ∀ (W : C.Obj) (_ : LocalObject C S W),
    Function.Bijective fun g : C.Hom target W => C.comp map g

/-- Precomposition with an isomorphism is a bijection. -/
theorem iso_bijective (C : Category.{u}) {X Y : C.Obj} (f : C.Hom X Y) (g : C.Hom Y X)
    (hfg : C.comp f g = C.id X) (hgf : C.comp g f = C.id Y) (W : C.Obj) :
    Function.Bijective fun h : C.Hom Y W => C.comp f h := by
  constructor
  · intro h₁ h₂ h
    have h' := _root_.congrArg (C.comp g) h
    simpa only [← C.assoc, hgf, C.id_comp] using h'
  · intro h
    exact ⟨C.comp g h, by simp only [← C.assoc, hfg, C.id_comp]⟩

/-- Every isomorphism is a local equivalence. -/
noncomputable def isoLocalEquiv (C : Category.{u}) (S : MorphismClass C)
    {X Y : C.Obj} (f : C.Hom X Y) (g : C.Hom Y X)
    (hfg : C.comp f g = C.id X) (hgf : C.comp g f = C.id Y) :
    LocalEquivalence C S where
  source := X
  target := Y
  map := f
  local_bijection := fun W _ => iso_bijective C f g hfg hgf W

/-- Every map of the class is a local equivalence. -/
noncomputable def memLocalEquiv (C : Category.{u}) (S : MorphismClass C)
    {X Y : C.Obj} (f : C.Hom X Y) (hf : S.mem f) : LocalEquivalence C S where
  source := X
  target := Y
  map := f
  local_bijection := fun _ hW => hW.bijective f hf

/-- A local equivalence between local objects is an isomorphism. -/
theorem LocalEquivalence.iso_of_local {C : Category.{u}} {S : MorphismClass C}
    (e : LocalEquivalence C S) (hs : LocalObject C S e.source)
    (ht : LocalObject C S e.target) :
    ∃ g : C.Hom e.target e.source,
      C.comp e.map g = C.id e.source ∧ C.comp g e.map = C.id e.target := by
  obtain ⟨g, hg⟩ := (e.local_bijection _ hs).2 (C.id e.source)
  refine ⟨g, hg, (e.local_bijection _ ht).1 ?_⟩
  have hg' : C.comp e.map g = C.id e.source := hg
  show C.comp e.map (C.comp g e.map) = C.comp e.map (C.id e.target)
  rw [← C.assoc, hg', C.id_comp, C.comp_id]

/-! ## Localization functors -/

/-- A localization functor with respect to a class of maps. -/
structure LocalizationFunctor (C : Category.{u}) (S : MorphismClass C) where
  /-- The localization functor. -/
  L : Functor C C
  /-- The natural transformation η : Id → L. -/
  unit : NatTrans (Functor.identity C) L
  /-- The values of L are local. -/
  isLocal : ∀ X : C.Obj, LocalObject C S (L.mapObj X)
  /-- The unit is a local equivalence. -/
  unit_bijective : ∀ (X W : C.Obj), LocalObject C S W →
    Function.Bijective fun g : C.Hom (L.mapObj X) W => C.comp (unit.component X) g

/-- L inverts S-maps. -/
theorem LocalizationFunctor.inverts {C : Category.{u}} {S : MorphismClass C}
    (F : LocalizationFunctor C S) {X Y : C.Obj} (f : C.Hom X Y) (hf : S.mem f) :
    ∃ g : C.Hom (F.L.mapObj Y) (F.L.mapObj X),
      C.comp (F.L.mapHom f) g = C.id (F.L.mapObj X) := by
  obtain ⟨h, hh⟩ := ((F.isLocal X).bijective f hf).2 (F.unit.component X)
  obtain ⟨g, hg⟩ := (F.unit_bijective Y _ (F.isLocal X)).2 h
  refine ⟨g, (F.unit_bijective X _ (F.isLocal X)).1 ?_⟩
  have hh' : C.comp f h = F.unit.component X := hh
  have hg' : C.comp (F.unit.component Y) g = h := hg
  have hn : C.comp f (F.unit.component Y) =
      C.comp (F.unit.component X) (F.L.mapHom f) := F.unit.naturality f
  show C.comp (F.unit.component X) (C.comp (F.L.mapHom f) g) =
    C.comp (F.unit.component X) (C.id _)
  have h₁ := (C.assoc (F.unit.component X) (F.L.mapHom f) g).symm
  have h₂ := _root_.congrArg (fun k => C.comp k g) hn.symm
  have h₃ := C.assoc f (F.unit.component Y) g
  have h₄ := _root_.congrArg (C.comp f) hg'
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (hh'.trans (C.comp_id _).symm))))

/-- The unit at a local object is an isomorphism, so `L` changes nothing there. -/
theorem LocalizationFunctor.unit_iso {C : Category.{u}} {S : MorphismClass C}
    (F : LocalizationFunctor C S) (W : C.Obj) (hW : LocalObject C S W) :
    ∃ r : C.Hom (F.L.mapObj W) W,
      C.comp (F.unit.component W) r = C.id W ∧
        C.comp r (F.unit.component W) = C.id (F.L.mapObj W) := by
  obtain ⟨r, hr⟩ := (F.unit_bijective W W hW).2 (C.id W)
  have hr' : C.comp (F.unit.component W) r = C.id W := hr
  refine ⟨r, hr', (F.unit_bijective W _ (F.isLocal W)).1 ?_⟩
  show C.comp (F.unit.component W) (C.comp r (F.unit.component W)) =
    C.comp (F.unit.component W) (C.id (F.L.mapObj W))
  have h := (C.assoc (F.unit.component W) r (F.unit.component W)).symm
  have h' := _root_.congrArg (fun k => C.comp k (F.unit.component W)) hr'
  exact h.trans (h'.trans ((C.id_comp _).trans (C.comp_id _).symm))

/-- Idempotence up to isomorphism: the unit at `L X` is an isomorphism. -/
theorem LocalizationFunctor.unit_iso_obj {C : Category.{u}} {S : MorphismClass C}
    (F : LocalizationFunctor C S) (X : C.Obj) :
    ∃ r : C.Hom (F.L.mapObj (F.L.mapObj X)) (F.L.mapObj X),
      C.comp (F.unit.component (F.L.mapObj X)) r = C.id (F.L.mapObj X) ∧
        C.comp r (F.unit.component (F.L.mapObj X)) = C.id (F.L.mapObj (F.L.mapObj X)) :=
  F.unit_iso _ (F.isLocal X)

/-- A map to a local object extends along the unit, as a computational path. -/
noncomputable def LocalizationFunctor.extend_path {C : Category.{u}} {S : MorphismClass C}
    (F : LocalizationFunctor C S) (X W : C.Obj) (hW : LocalObject C S W) (f : C.Hom X W) :
    Path (C.comp (F.unit.component X) ((F.unit_bijective X W hW).2 f).choose) f :=
  Path.stepChain ((F.unit_bijective X W hW).2 f).choose_spec

/-- The identity localization with respect to the empty class. -/
noncomputable def trivialLocalization (C : Category.{u}) :
    LocalizationFunctor C ⟨fun _ => False⟩ where
  L := Functor.identity C
  unit := {
    component := fun X => C.id X
    naturality := fun f => by
      show C.comp ((Functor.identity C).mapHom f) (C.id _) =
           C.comp (C.id _) ((Functor.identity C).mapHom f)
      unfold Functor.identity
      simp only
      rw [C.comp_id, C.id_comp]
  }
  isLocal := fun X => localEmpty C X
  unit_bijective := fun X W _ =>
    iso_bijective C (C.id X) (C.id X) (C.id_comp _) (C.id_comp _) W

/-! ## Example: rounding up to an odd integer -/

/-- The ordered set of integers as a category. -/
abbrev intCategory : Category.{0} where
  Obj := Int
  Hom x y := PLift (x ≤ y)
  id x := ⟨Int.le_refl x⟩
  comp f g := ⟨Int.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The maps `2k → 2k + 1`. -/
def evenSteps : MorphismClass intCategory where
  mem := fun {x y} _ => (x : Int) % 2 = 0 ∧ (y : Int) = x + 1

/-- Two maps of `intCategory` with the same endpoints are equal. -/
theorem intCategory_hom_eq {x y : Int} (f g : intCategory.Hom x y) : f = g := by
  cases f
  cases g
  rfl

/-- The local objects are the odd integers. -/
theorem int_local_iff (w : Int) :
    LocalObject intCategory evenSteps w ↔ w % 2 = 1 := by
  constructor
  · intro h
    by_contra hw
    have h1 : w ≤ w + 1 := by omega
    have h2 : w % 2 = 0 := by omega
    have hb := h.bijective (X := w) (Y := (w + 1 : Int)) ⟨h1⟩ ⟨h2, rfl⟩
    obtain ⟨⟨g⟩, -⟩ := hb.2 ⟨Int.le_refl w⟩
    have g' : w + 1 ≤ w := g
    omega
  · intro hw
    have key : ∀ x y : Int, x % 2 = 0 → y = x + 1 → x ≤ w → y ≤ w := by omega
    exact ⟨fun {x y} f hf => ⟨fun a b _ => intCategory_hom_eq a b, fun g =>
      ⟨⟨key x y hf.1 hf.2 g.down⟩, rfl⟩⟩⟩

/-- Zero is not local. -/
theorem int_zero_not_local : ¬ LocalObject intCategory evenSteps (0 : Int) := by
  rw [int_local_iff]
  decide

/-- The next odd integer. -/
def nextOdd (x : Int) : Int := 2 * (x / 2) + 1

theorem nextOdd_mono {x y : Int} (h : x ≤ y) : nextOdd x ≤ nextOdd y := by
  unfold nextOdd
  omega

theorem nextOdd_odd (x : Int) : nextOdd x % 2 = 1 := by
  unfold nextOdd
  omega

theorem nextOdd_eq {x : Int} (h : x % 2 = 1) : nextOdd x = x := by
  unfold nextOdd
  omega

theorem le_nextOdd (x : Int) : x ≤ nextOdd x := by
  unfold nextOdd
  omega

/-- Rounding up twice is rounding up once, as a computational path. -/
noncomputable def nextOdd_path (x : Int) : Path (nextOdd (nextOdd x)) (nextOdd x) :=
  Path.stepChain (nextOdd_eq (nextOdd_odd x))

/-- Rounding up to the next odd integer localizes any class whose local objects are the odd
integers. -/
def roundUpLocalization (S : MorphismClass intCategory)
    (hS : ∀ w : Int, LocalObject intCategory S w ↔ w % 2 = 1) :
    LocalizationFunctor intCategory S where
  L :=
    { mapObj := nextOdd
      mapHom := fun f => ⟨nextOdd_mono f.down⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unit :=
    { component := fun x => ⟨le_nextOdd x⟩
      naturality := fun _ => rfl }
  isLocal := fun x => (hS _).mpr (nextOdd_odd x)
  unit_bijective := fun x w hw => by
    refine ⟨fun a b _ => intCategory_hom_eq a b, fun g => ⟨⟨?_⟩, rfl⟩⟩
    have h := nextOdd_mono g.down
    rwa [nextOdd_eq ((hS w).mp hw)] at h

/-- Rounding up to the next odd integer is the localization functor. -/
def oddLocalization : LocalizationFunctor intCategory evenSteps :=
  roundUpLocalization evenSteps int_local_iff

/-- The identity functor is not a localization functor for these maps. -/
theorem int_identity_not_localization (F : LocalizationFunctor intCategory evenSteps) :
    F.L.mapObj ≠ fun x => x := by
  intro h
  have h0 := F.isLocal (0 : Int)
  rw [h] at h0
  exact int_zero_not_local h0

/-! ## Bousfield localization -/

/-- A homology theory on `C`: a family of functors from `C` to types, one in each degree.
No exactness or excision axiom is assumed. -/
structure HomologyTheory (C : Category.{u}) where
  /-- Homology. -/
  H : C.Obj → Nat → Type u
  /-- The induced map. -/
  map : ∀ {X Y : C.Obj} {n : Nat}, C.Hom X Y → H X n → H Y n
  /-- Identities induce identities. -/
  map_id : ∀ (X : C.Obj) (n : Nat) (x : H X n), map (C.id X) x = x
  /-- Composites induce composites. -/
  map_comp : ∀ {X Y Z : C.Obj} {n : Nat} (f : C.Hom X Y) (g : C.Hom Y Z) (x : H X n),
    map (C.comp f g) x = map g (map f x)

/-- The E-equivalences: the maps inducing a bijection in every degree. -/
def HomologyTheory.equivalences {C : Category.{u}} (E : HomologyTheory C) :
    MorphismClass C where
  mem f := ∀ n : Nat, Function.Bijective (E.map (n := n) f)

/-- Bousfield localization with respect to a homology theory: a localization functor
for its equivalences. -/
structure BousfieldLocalization (C : Category.{u}) (E : HomologyTheory C) where
  /-- The localization functor. -/
  locFunctor : LocalizationFunctor C E.equivalences

/-- Homology in degree zero of `x` is the set of `k` with `2 k ≤ x`. -/
def intH (x : Int) : Nat → Type
  | 0 => {k : Int // 2 * k ≤ x}
  | _ + 1 => PUnit

/-- The inclusions induced by `x ≤ y`. -/
def intHmap {x y : Int} (h : x ≤ y) : (n : Nat) → intH x n → intH y n
  | 0 => fun k => ⟨k.1, Int.le_trans k.2 h⟩
  | _ + 1 => fun _ => PUnit.unit

/-- A homology theory on the ordered set of integers. -/
def intHomology : HomologyTheory intCategory where
  H := intH
  map {_ _ n} f := intHmap f.down n
  map_id _ n _ := by cases n <;> rfl
  map_comp {_ _ _ n} _ _ _ := by cases n <;> rfl

/-- The equivalences of `intHomology` are the maps `x → y` with `x / 2 = y / 2`. -/
theorem int_homology_equivalence_iff {x y : Int} (f : intCategory.Hom x y) :
    intHomology.equivalences.mem f ↔ x / 2 = y / 2 := by
  have hxy : x ≤ y := f.down
  constructor
  · intro h
    have hk : 2 * (y / 2) ≤ y := by omega
    obtain ⟨⟨k, hk'⟩, e⟩ := (h 0).2 (⟨y / 2, hk⟩ : intH y 0)
    have e' : k = y / 2 := _root_.congrArg Subtype.val e
    omega
  · intro h n
    cases n with
    | zero =>
      refine ⟨fun a b e => Subtype.ext ?_, fun c => ?_⟩
      · have e' := _root_.congrArg Subtype.val e
        exact e'
      · have hc : 2 * c.1 ≤ y := c.2
        have hx : 2 * c.1 ≤ x := by omega
        exact ⟨⟨c.1, hx⟩, rfl⟩
    | succ n => exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

/-- The local objects of `intHomology` are again the odd integers. -/
theorem int_homology_local_iff (w : Int) :
    LocalObject intCategory intHomology.equivalences w ↔ w % 2 = 1 := by
  constructor
  · intro h
    by_contra hw
    have h1 : w ≤ w + 1 := by omega
    have h2 : w / 2 = (w + 1) / 2 := by omega
    have hb := h.bijective (X := w) (Y := (w + 1 : Int)) ⟨h1⟩
      ((int_homology_equivalence_iff _).mpr h2)
    obtain ⟨⟨g⟩, -⟩ := hb.2 ⟨Int.le_refl w⟩
    have g' : w + 1 ≤ w := g
    omega
  · intro hw
    refine ⟨fun {x y} f hf => ⟨fun a b _ => intCategory_hom_eq a b, fun g => ?_⟩⟩
    have hxy := (int_homology_equivalence_iff f).mp hf
    have hx : x ≤ (w : Int) := g.down
    have key : ∀ x y : Int, x / 2 = y / 2 → x ≤ w → y ≤ w := by omega
    exact ⟨⟨key x y hxy hx⟩, rfl⟩

/-- Rounding up is the Bousfield localization with respect to `intHomology`. -/
def intBousfield : BousfieldLocalization intCategory intHomology where
  locFunctor := roundUpLocalization _ int_homology_local_iff

/-! ## Nullification -/

/-- `W` is A-null if every map `A → W` factors through `toPoint : A → point` in exactly one
way. -/
def IsNull (C : Category.{u}) {A point : C.Obj} (toPoint : C.Hom A point) (W : C.Obj) :
    Prop :=
  Function.Bijective fun g : C.Hom point W => C.comp toPoint g

/-- A-nullification: localization with respect to the map A → point. -/
structure Nullification (C : Category.{u}) (A : C.Obj) where
  /-- The point. -/
  point : C.Obj
  /-- The point is terminal: every object has a map to it. -/
  terminal : ∀ X : C.Obj, C.Hom X point
  /-- The point is terminal: there is only one such map. -/
  terminal_unique : ∀ (X : C.Obj) (f : C.Hom X point), f = terminal X
  /-- The map A → point. -/
  toPoint : C.Hom A point
  /-- The nullification functor P_A. -/
  pA : Functor C C
  /-- Unit map X → P_A(X). -/
  unit : ∀ (X : C.Obj), C.Hom X (pA.mapObj X)
  /-- The unit is natural. -/
  unit_natural : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (unit Y) = C.comp (unit X) (pA.mapHom f)
  /-- P_A(X) is A-null: every map A → P_A(X) comes from exactly one point of P_A(X). -/
  isNull : ∀ X : C.Obj, IsNull C toPoint (pA.mapObj X)
  /-- The unit is universal among the maps to A-null objects. -/
  unit_bijective : ∀ X W : C.Obj, IsNull C toPoint W →
    Function.Bijective fun g : C.Hom (pA.mapObj X) W => C.comp (unit X) g

/-- The unit at an A-null object is an isomorphism, so P_A changes nothing there. -/
theorem Nullification.unit_iso {C : Category.{u}} {A : C.Obj} (N : Nullification C A)
    (W : C.Obj) (hW : IsNull C N.toPoint W) :
    ∃ r : C.Hom (N.pA.mapObj W) W,
      C.comp (N.unit W) r = C.id W ∧ C.comp r (N.unit W) = C.id (N.pA.mapObj W) := by
  obtain ⟨r, hr⟩ := (N.unit_bijective W W hW).2 (C.id W)
  have hr' : C.comp (N.unit W) r = C.id W := hr
  refine ⟨r, hr', (N.unit_bijective W _ (N.isNull W)).1 ?_⟩
  show C.comp (N.unit W) (C.comp r (N.unit W)) = C.comp (N.unit W) (C.id _)
  rw [← C.assoc, hr', C.id_comp, C.comp_id]

/-- Trivial nullification: nullification with respect to a terminal object does nothing. -/
noncomputable def trivialNullification (C : Category.{u}) (pt : C.Obj)
    (terminal : ∀ X : C.Obj, C.Hom X pt)
    (terminal_unique : ∀ (X : C.Obj) (f : C.Hom X pt), f = terminal X) :
    Nullification C pt where
  point := pt
  terminal := terminal
  terminal_unique := terminal_unique
  toPoint := C.id pt
  pA := Functor.identity C
  unit := fun X => C.id X
  unit_natural := fun f => (C.comp_id f).trans (C.id_comp f).symm
  unit_bijective := fun X W _ =>
    iso_bijective C (C.id X) (C.id X) (C.id_comp _) (C.id_comp _) W
  isNull := fun X => iso_bijective C (C.id pt) (C.id pt) (C.id_comp _) (C.id_comp _) X

/-! ## Cellularization -/

/-- A map is an A-equivalence if it induces a bijection on the maps from A. -/
def IsCellEquiv (C : Category.{u}) (A : C.Obj) {Y Z : C.Obj} (f : C.Hom Y Z) : Prop :=
  Function.Bijective fun g : C.Hom A Y => C.comp g f

/-- `X` is A-cellular if every A-equivalence induces a bijection on the maps from `X`. -/
def IsCellular (C : Category.{u}) (A X : C.Obj) : Prop :=
  ∀ {Y Z : C.Obj} (f : C.Hom Y Z), IsCellEquiv C A f →
    Function.Bijective fun g : C.Hom X Y => C.comp g f

/-- `A` itself is A-cellular. -/
theorem isCellular_self (C : Category.{u}) (A : C.Obj) : IsCellular C A A :=
  fun _ hf => hf

/-- A-cellularization: the best approximation of an object by an A-cellular one. -/
structure Cellularization (C : Category.{u}) (A : C.Obj) where
  /-- The cellularization functor CW_A. -/
  cwA : Functor C C
  /-- Counit map CW_A(X) → X. -/
  counit : ∀ (X : C.Obj), C.Hom (cwA.mapObj X) X
  /-- The counit is natural. -/
  counit_natural : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (cwA.mapHom f) (counit Y) = C.comp (counit X) f
  /-- The counit is an A-equivalence: maps A → X lift uniquely to CW_A(X). -/
  counit_bijective : ∀ X : C.Obj, IsCellEquiv C A (counit X)
  /-- CW_A(X) is A-cellular. -/
  cellular : ∀ X : C.Obj, IsCellular C A (cwA.mapObj X)

/-- The counit at an A-cellular object is an isomorphism. -/
theorem Cellularization.counit_iso {C : Category.{u}} {A : C.Obj} (W : Cellularization C A)
    (X : C.Obj) (hX : IsCellular C A X) :
    ∃ s : C.Hom X (W.cwA.mapObj X),
      C.comp s (W.counit X) = C.id X ∧ C.comp (W.counit X) s = C.id (W.cwA.mapObj X) := by
  obtain ⟨s, hs⟩ := (hX (W.counit X) (W.counit_bijective X)).2 (C.id X)
  have hs' : C.comp s (W.counit X) = C.id X := hs
  refine ⟨s, hs', (W.cellular X (W.counit X) (W.counit_bijective X)).1 ?_⟩
  show C.comp (C.comp (W.counit X) s) (W.counit X) = C.comp (C.id _) (W.counit X)
  rw [C.assoc, hs', C.comp_id, C.id_comp]

/-- If every object is A-cellular, then the identity is the cellularization. -/
noncomputable def trivialCellularization (C : Category.{u}) (A : C.Obj)
    (hA : ∀ X : C.Obj, IsCellular C A X) : Cellularization C A where
  cwA := Functor.identity C
  counit := fun X => C.id X
  counit_natural := fun f => (C.comp_id f).trans (C.id_comp f).symm
  counit_bijective := fun X => by
    refine ⟨fun g h e => ?_, fun g => ⟨g, C.comp_id g⟩⟩
    have e' : C.comp g (C.id X) = C.comp h (C.id X) := e
    exact (C.comp_id g).symm.trans (e'.trans (C.comp_id h))
  cellular := hA

/-! ## Example: the ordered set `0 < 1` -/

/-- The ordered set `0 < 1` as a category. -/
abbrev twoCategory : Category.{0} where
  Obj := Fin 2
  Hom x y := PLift (x ≤ y)
  id x := ⟨le_refl x⟩
  comp f g := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Two maps of `twoCategory` with the same endpoints are equal. -/
theorem twoCategory_hom_eq {x y : Fin 2} (f g : twoCategory.Hom x y) : f = g := by
  cases f
  cases g
  rfl

/-- The map `0 → 1`. -/
def twoArrow : twoCategory.Hom (0 : Fin 2) (1 : Fin 2) := ⟨by decide⟩

/-- The `0`-null objects are those equal to `1`. -/
theorem two_isNull_iff (W : Fin 2) : IsNull twoCategory twoArrow W ↔ W = 1 := by
  constructor
  · intro h
    have h0 : (0 : Fin 2) ≤ W := Fin.zero_le W
    obtain ⟨⟨g⟩, -⟩ := h.2 (⟨h0⟩ : twoCategory.Hom (0 : Fin 2) W)
    have g' : (1 : Fin 2) ≤ W := g
    omega
  · rintro rfl
    exact ⟨fun a b _ => twoCategory_hom_eq a b,
      fun g => ⟨⟨le_refl _⟩, twoCategory_hom_eq _ _⟩⟩

/-- Every map into `1`. -/
def twoToOne (x : Fin 2) : twoCategory.Hom x (1 : Fin 2) := ⟨Fin.le_last x⟩

/-- Nullification at `0` sends both objects to `1`. -/
def twoNullification : Nullification twoCategory (0 : Fin 2) where
  point := (1 : Fin 2)
  terminal := twoToOne
  terminal_unique _ _ := twoCategory_hom_eq _ _
  toPoint := twoArrow
  pA :=
    { mapObj := fun _ => (1 : Fin 2)
      mapHom := fun _ => ⟨le_refl _⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unit := twoToOne
  unit_natural _ := twoCategory_hom_eq _ _
  isNull _ := (two_isNull_iff 1).mpr rfl
  unit_bijective X W hW := by
    obtain rfl := (two_isNull_iff W).mp hW
    exact ⟨fun a b _ => twoCategory_hom_eq a b,
      fun g => ⟨⟨le_refl _⟩, twoCategory_hom_eq _ _⟩⟩

/-- Every nullification at `0` sends every object to `1`. -/
theorem two_nullification_obj (N : Nullification twoCategory (0 : Fin 2)) (X : Fin 2) :
    N.pA.mapObj X = (1 : Fin 2) := by
  have h := N.isNull X
  have h1 : (1 : Fin 2) ≤ N.point := (N.terminal (1 : Fin 2)).down
  have h2 : ∀ p : Fin 2, 1 ≤ p → p = 1 := by decide
  have key : ∀ (p : Fin 2) (t : twoCategory.Hom (0 : Fin 2) p), p = 1 →
      ∀ W : Fin 2, IsNull twoCategory t W → W = 1 := by
    rintro p t rfl W hW
    rw [twoCategory_hom_eq t twoArrow] at hW
    exact (two_isNull_iff W).mp hW
  exact key _ N.toPoint (h2 _ h1) _ h

/-- The `0`-cellular objects are those equal to `0`. -/
theorem two_isCellular_iff (X : Fin 2) : IsCellular twoCategory (0 : Fin 2) X ↔ X = 0 := by
  constructor
  · intro h
    have eq : IsCellEquiv twoCategory (0 : Fin 2) twoArrow :=
      ⟨fun a b _ => twoCategory_hom_eq a b, fun _ => ⟨⟨le_refl _⟩, twoCategory_hom_eq _ _⟩⟩
    have hX : X ≤ (1 : Fin 2) := Fin.le_last X
    obtain ⟨⟨g⟩, -⟩ := (h twoArrow eq).2 (⟨hX⟩ : twoCategory.Hom X (1 : Fin 2))
    have g' : X ≤ (0 : Fin 2) := g
    omega
  · rintro rfl Y Z f _
    exact ⟨fun a b _ => twoCategory_hom_eq a b,
      fun _ => ⟨⟨Fin.zero_le Y⟩, twoCategory_hom_eq _ _⟩⟩

/-- Cellularization at `0` sends both objects to `0`. -/
def twoCellularization : Cellularization twoCategory (0 : Fin 2) where
  cwA :=
    { mapObj := fun _ => (0 : Fin 2)
      mapHom := fun _ => ⟨le_refl _⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  counit X := ⟨Fin.zero_le X⟩
  counit_natural _ := twoCategory_hom_eq _ _
  counit_bijective _X :=
    ⟨fun a b _ => twoCategory_hom_eq a b,
      fun _ => ⟨⟨le_refl _⟩, twoCategory_hom_eq _ _⟩⟩
  cellular _ := (two_isCellular_iff 0).mpr rfl

/-- Every cellularization at `0` sends every object to `0`. -/
theorem two_cellularization_obj (W : Cellularization twoCategory (0 : Fin 2)) (X : Fin 2) :
    W.cwA.mapObj X = (0 : Fin 2) :=
  (two_isCellular_iff _).mp (W.cellular X)

end LocalizationTheory
end Homotopy
end Path
end ComputationalPaths
