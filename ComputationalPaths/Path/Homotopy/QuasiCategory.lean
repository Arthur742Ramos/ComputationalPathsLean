/-
# Quasi-categories and inner Kan complexes

This module introduces quasi-categories as simplicial sets with inner horn
fillers. We package composition via the inner horn Lambda^2_1, provide mapping
spaces as Kan complexes, define a minimal homotopy category data structure, and
define left/right fibration data. The nerve of `0 < 1` is the worked example.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `QuasiCategory` | Quasi-categories as inner Kan complexes |
| `QuasiCategory.comp` | Composition via inner horn fillers |
| `QuasiCategory.comp_assoc` | Composition is associative up to a 2-simplex |
| `MappingSpaceData` | Mapping spaces as Kan complexes |
| `HomotopyCategoryData` | Minimal homotopy category data |
| `NerveQuasiCategory` | Nerve data with an inner Kan structure |
| `LeftFibrationData` | Left fibration horn lifting |
| `RightFibrationData` | Right fibration horn lifting |
| `left_fibration_pullback` | Left fibrations are stable under pullback |
| `intervalQuasiCategory` | The nerve of `0 < 1`, which has no morphism from 1 to 0 |

## References

- Joyal, "Quasi-categories and Kan complexes"
- Lurie, "Higher Topos Theory"
- Goerss & Jardine, "Simplicial Homotopy Theory"
-/

import ComputationalPaths.Path.Homotopy.KanComplex
import ComputationalPaths.Path.Homotopy.NerveRealization
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Homotopy

open KanComplex
open NerveRealization

universe u v w

/-! ## Quasi-categories as inner Kan complexes -/

/-- A quasi-category is a simplicial set with fillers for all inner horns. -/
structure QuasiCategory.{u_1} where
  /-- The underlying simplicial set. -/
  sset : SSetData.{u_1}
  /-- The simplicial identities. -/
  identities : SimplicialIdentities sset
  /-- Inner horn fillers. -/
  innerKan : InnerKanProperty sset

namespace QuasiCategory

/-- Objects are 0-simplices. -/
noncomputable def obj (C : QuasiCategory) : Type u :=
  C.sset.obj 0

/-- Morphisms are 1-simplices. -/
noncomputable def mor (C : QuasiCategory) : Type u :=
  C.sset.obj 1

/-- Source of a morphism (face d1). -/
noncomputable def source (C : QuasiCategory) (f : C.mor) : C.obj :=
  C.sset.face 0 ⟨1, by omega⟩ f

/-- Target of a morphism (face d0). -/
noncomputable def target (C : QuasiCategory) (f : C.mor) : C.obj :=
  C.sset.face 0 ⟨0, by omega⟩ f

/-- Identity morphism via degeneracy. -/
noncomputable def id (C : QuasiCategory) (x : C.obj) : C.mor :=
  C.sset.degen 0 ⟨0, by omega⟩ x

/-- 2-simplices of a quasi-category. -/
noncomputable def twoSimplex (C : QuasiCategory) : Type u :=
  C.sset.obj 2

/-- Composability of morphisms in a quasi-category. -/
structure Composable (C : QuasiCategory) (f g : C.mor) : Prop where
  /-- The target of f agrees with the source of g. -/
  target_eq : C.target f = C.source g

/-- The source of an identity morphism. -/
theorem source_id (C : QuasiCategory) (x : C.obj) : C.source (C.id x) = x :=
  C.identities.face_degen_succ 0 ⟨0, by omega⟩ x

/-- The target of an identity morphism. -/
theorem target_id (C : QuasiCategory) (x : C.obj) : C.target (C.id x) = x :=
  C.identities.face_degen_self 0 ⟨0, by omega⟩ x

/-- The inner horn Lambda^2_1 determined by two composable edges. -/
noncomputable def compHorn (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) :
    HornData C.sset 1 ⟨1, by omega⟩ where
  faces := fun i _ => if i.val = 0 then g else f
  compat := by
    intro i j hi hj h
    have hi1 : i.val ≠ 1 := fun e => hi (Fin.ext e)
    have hj1 : j.val ≠ 1 := fun e => hj (Fin.ext e)
    have hj3 : j.val < 3 := j.2
    have ei : i.val = 0 := by omega
    have ej : j.val = 2 := by omega
    have e2 : ¬ (2 : Nat) = 0 := by decide
    simp only [ei, ej, e2, if_true, if_false]
    exact hfg.target_eq

/-- The chosen inner horn filler used for composition. -/
noncomputable def compFiller (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) :
    HornFiller C.sset 1 ⟨1, by omega⟩ (compHorn C f g hfg) :=
  by
    have hk : InnerHorn 1 ⟨1, by omega⟩ := by
      constructor <;> decide
    exact C.innerKan.fill 1 ⟨1, by omega⟩ hk (compHorn C f g hfg)

/-- The first edge of the filler is `f`. -/
theorem compFiller_first (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) :
    C.sset.face 1 ⟨2, by omega⟩ (C.compFiller f g hfg).simplex = f :=
  (C.compFiller f g hfg).face_match ⟨2, by omega⟩
    (fun e => absurd (_root_.congrArg Fin.val e) (by decide))

/-- The second edge of the filler is `g`. -/
theorem compFiller_second (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) :
    C.sset.face 1 ⟨0, by omega⟩ (C.compFiller f g hfg).simplex = g :=
  (C.compFiller f g hfg).face_match ⟨0, by omega⟩
    (fun e => absurd (_root_.congrArg Fin.val e) (by decide))

/-- Composition via the inner horn filler (face d1 of the filler). -/
noncomputable def comp (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) : C.mor :=
  C.sset.face 1 ⟨1, by omega⟩ (compFiller C f g hfg).simplex

/-- A composite starts where the first morphism starts. -/
theorem source_comp (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) :
    C.source (C.comp f g hfg) = C.source f := by
  have h := C.identities.face_face 0 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
    (C.compFiller f g hfg).simplex
  exact h.symm.trans (_root_.congrArg C.source (C.compFiller_first f g hfg))

/-- A composite ends where the second morphism ends. -/
theorem target_comp (C : QuasiCategory) (f g : C.mor) (hfg : C.Composable f g) :
    C.target (C.comp f g hfg) = C.target g := by
  have h := C.identities.face_face 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    (C.compFiller f g hfg).simplex
  exact h.trans (_root_.congrArg C.target (C.compFiller_second f g hfg))

/-- Morphisms from `a` to `b`. -/
def Hom (C : QuasiCategory) (a b : C.obj) : Type u :=
  {f : C.mor // C.source f = a ∧ C.target f = b}

/-- Morphisms that meet in an object are composable. -/
theorem Hom.composable {C : QuasiCategory} {a b c : C.obj} (f : C.Hom a b) (g : C.Hom b c) :
    C.Composable f.1 g.1 :=
  ⟨f.2.2.trans g.2.1.symm⟩

end QuasiCategory

/-! ## Mapping spaces -/

/-- Mapping space data for a quasi-category, valued in Kan complexes. -/
structure MappingSpaceData.{u_1, u_2} (C : QuasiCategory.{u_1}) where
  /-- Mapping space simplicial set. -/
  map : C.obj → C.obj → SSetData.{u_2}
  /-- The simplicial identities. -/
  identities : ∀ x y : C.obj, SimplicialIdentities (map x y)
  /-- Each mapping space is a Kan complex. -/
  kan : ∀ x y : C.obj, KanFillerProperty (map x y)

namespace MappingSpaceData

variable {C : QuasiCategory}

/-- Map(x,y) as a simplicial set. -/
abbrev Map (M : MappingSpaceData C) (x y : C.obj) : SSetData :=
  M.map x y

/-- The mapping space Map(x,y) is Kan. -/
  noncomputable def mapIsKan (M : MappingSpaceData C) (x y : C.obj) :
      KanFillerProperty (Map M x y) :=
    M.kan x y

end MappingSpaceData

/-! ## Homotopy category data -/

/-- Raw homotopy category data associated to a quasi-category, before quotienting
by 2-simplex homotopy and proving the category laws. -/
structure RawHomotopyCategoryData (C : QuasiCategory) where
  /-- Objects. -/
  obj : Type u
  /-- Morphisms. -/
  hom : obj → obj → Type u
  /-- Identities. -/
  id : (a : obj) → hom a a
  /-- Composition. -/
  comp : {a b c : obj} → hom a b → hom b c → hom a c

/-- Law-bearing homotopy category data.  The laws are explicit path witnesses
rather than `True` placeholders. -/
structure HomotopyCategoryData.{u_1, u_2} (C : QuasiCategory.{u_1}) extends RawHomotopyCategoryData.{u_2, _} C where
  /-- Left identity law as a computational path. -/
  id_comp : ∀ {a b} (f : hom a b), Path (comp (id a) f) f
  /-- Right identity law as a computational path. -/
  comp_id : ∀ {a b} (f : hom a b), Path (comp f (id b)) f
  /-- Associativity law as a computational path. -/
  comp_assoc : ∀ {a b c d} (f : hom a b) (g : hom b c) (h : hom c d),
    Path (comp (comp f g) h) (comp f (comp g h))

/-- The raw homotopy-category operations induced by a quasi-category.  The composite
of two morphisms is the chosen one, so the category laws hold only up to 2-simplices:
see `QuasiCategory.id_comp'` and `QuasiCategory.comp_assoc`. -/
noncomputable def homotopyCategory (C : QuasiCategory) : RawHomotopyCategoryData C where
  obj := C.obj
  hom := C.Hom
  id := fun a => ⟨C.id a, C.source_id a, C.target_id a⟩
  comp := fun f g => ⟨C.comp f.1 g.1 (QuasiCategory.Hom.composable f g),
    (C.source_comp _ _ _).trans f.2.1, (C.target_comp _ _ _).trans g.2.2⟩

/-- Upgrade raw homotopy-category operations with externally supplied path laws. -/
noncomputable def homotopyCategoryWithLaws (C : QuasiCategory)
    (id_comp : ∀ {a b} (f : (homotopyCategory C).hom a b),
      Path ((homotopyCategory C).comp ((homotopyCategory C).id a) f) f)
    (comp_id : ∀ {a b} (f : (homotopyCategory C).hom a b),
      Path ((homotopyCategory C).comp f ((homotopyCategory C).id b)) f)
    (comp_assoc : ∀ {a b c d}
      (f : (homotopyCategory C).hom a b)
      (g : (homotopyCategory C).hom b c)
      (h : (homotopyCategory C).hom c d),
      Path
        ((homotopyCategory C).comp ((homotopyCategory C).comp f g) h)
        ((homotopyCategory C).comp f ((homotopyCategory C).comp g h))) :
    HomotopyCategoryData C where
  toRawHomotopyCategoryData := homotopyCategory C
  id_comp := id_comp
  comp_id := comp_id
  comp_assoc := comp_assoc

/-! ## Nerves as quasi-categories -/

/-- Nerve data for a small category together with an inner Kan structure on it.  For
the ordered set `0 < 1` see `intervalQuasiCategory`. -/
structure NerveQuasiCategory.{u_1, u_2} (C : SmallCatData.{u_1}) where
  /-- Nerve data. -/
  nerveData : AbstractNerveData.{_, u_2} C
  /-- The simplicial identities. -/
  identities : SimplicialIdentities nerveData.sset
  /-- The nerve satisfies the inner Kan condition. -/
  innerKan : InnerKanProperty nerveData.sset

/-- The nerve as a quasi-category. -/
def NerveQuasiCategory.toQuasiCategory {C : SmallCatData} (N : NerveQuasiCategory C) :
    QuasiCategory where
  sset := N.nerveData.sset
  identities := N.identities
  innerKan := N.innerKan

/-! ## Left and right fibrations -/

/-- Left horns: inner horns or k = 0. -/
noncomputable def LeftHorn (n : Nat) (k : Fin (n + 2)) : Prop :=
  k.val = 0 ∨ InnerHorn n k

/-- Right horns: inner horns or k = n+1. -/
noncomputable def RightHorn (n : Nat) (k : Fin (n + 2)) : Prop :=
  k.val = n + 1 ∨ InnerHorn n k

/-- Left fibration data between simplicial sets. -/
structure LeftFibrationData (S T : SSetData) where
  /-- The underlying simplicial map. -/
  map : SSetMap S T
  /-- Lifting property for left horns. -/
  lift : ∀ (n : Nat) (k : Fin (n + 2)) (_ : LeftHorn n k)
    (horn : HornData S n k)
    (tFiller : HornFiller T n k (horn.map map)),
    ∃ (sFiller : HornFiller S n k horn),
      map.map (n + 1) sFiller.simplex = tFiller.simplex

/-- Right fibration data between simplicial sets. -/
structure RightFibrationData (S T : SSetData) where
  /-- The underlying simplicial map. -/
  map : SSetMap S T
  /-- Lifting property for right horns. -/
  lift : ∀ (n : Nat) (k : Fin (n + 2)) (_ : RightHorn n k)
    (horn : HornData S n k)
    (tFiller : HornFiller T n k (horn.map map)),
    ∃ (sFiller : HornFiller S n k horn),
      map.map (n + 1) sFiller.simplex = tFiller.simplex


/-! ## Theorems -/

/-- Inner horn filling: every inner horn in a quasi-category has a filler. -/
theorem inner_horn_filling (C : QuasiCategory) (n : Nat) (k : Fin (n + 2))
    (hk : InnerHorn n k) (horn : HornData C.sset n k) :
    Nonempty (HornFiller C.sset n k horn) :=
  ⟨InnerKanProperty.fill C.innerKan n k hk horn⟩

/-- The identity is a left unit: there is a 2-simplex that shows `f` as a composite of
the identity of its source and `f`. -/
theorem QuasiCategory.id_comp' (C : QuasiCategory) (f : C.mor) :
    ∃ σ : C.twoSimplex, C.sset.face 1 ⟨2, by omega⟩ σ = C.id (C.source f) ∧
      C.sset.face 1 ⟨0, by omega⟩ σ = f ∧ C.sset.face 1 ⟨1, by omega⟩ σ = f :=
  ⟨C.sset.degen 1 ⟨0, by omega⟩ f,
    C.identities.face_degen_gt 0 ⟨2, by omega⟩ ⟨0, by omega⟩ (by decide) f,
    C.identities.face_degen_self 1 ⟨0, by omega⟩ f,
    C.identities.face_degen_succ 1 ⟨0, by omega⟩ f⟩

/-- The identity is a right unit: there is a 2-simplex that shows `f` as a composite
of `f` and the identity of its target. -/
theorem QuasiCategory.comp_id' (C : QuasiCategory) (f : C.mor) :
    ∃ σ : C.twoSimplex, C.sset.face 1 ⟨2, by omega⟩ σ = f ∧
      C.sset.face 1 ⟨0, by omega⟩ σ = C.id (C.target f) ∧
      C.sset.face 1 ⟨1, by omega⟩ σ = f :=
  ⟨C.sset.degen 1 ⟨1, by omega⟩ f,
    C.identities.face_degen_succ 1 ⟨1, by omega⟩ f,
    C.identities.face_degen_lt 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) f,
    C.identities.face_degen_self 1 ⟨1, by omega⟩ f⟩

/-- Composability with a composite on the right. -/
theorem QuasiCategory.composable_comp (C : QuasiCategory) {f g h : C.mor}
    (hfg : C.Composable f g) (hgh : C.Composable g h) :
    C.Composable f (C.comp g h hgh) :=
  ⟨hfg.target_eq.trans (C.source_comp g h hgh).symm⟩

/-- The associativity horn in `Λ³₁`, made of the 2-simplices for `gh`, `f(gh)` and
`fg`. -/
noncomputable def QuasiCategory.assocHorn (C : QuasiCategory) (f g h : C.mor)
    (hfg : C.Composable f g) (hgh : C.Composable g h) :
    HornData C.sset 2 ⟨1, by omega⟩ where
  faces := fun i _ =>
    if i.val = 0 then (C.compFiller g h hgh).simplex
    else if i.val = 2 then
      (C.compFiller f (C.comp g h hgh) (C.composable_comp hfg hgh)).simplex
    else (C.compFiller f g hfg).simplex
  compat := by
    intro i j hi hj hij
    have hi1 : i.val ≠ 1 := fun e => hi (Fin.ext e)
    have hj1 : j.val ≠ 1 := fun e => hj (Fin.ext e)
    have hj4 : j.val < 4 := j.2
    have e20 : ¬ (2 : Nat) = 0 := by decide
    have e30 : ¬ (3 : Nat) = 0 := by decide
    have e32 : ¬ (3 : Nat) = 2 := by decide
    have hcases : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 0 ∧ j.val = 3) ∨
        (i.val = 2 ∧ j.val = 3) := by omega
    rcases hcases with ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩
    · simp only [ei, ej, e20, if_true, if_false]
      exact C.compFiller_second _ _ _
    · simp only [ei, ej, e30, e32, if_true, if_false]
      exact (C.compFiller_second _ _ _).trans (C.compFiller_first _ _ _).symm
    · simp only [ei, ej, e20, e30, e32, if_true, if_false]
      exact (C.compFiller_first _ _ _).trans (C.compFiller_first _ _ _).symm

/-- Composition is associative up to a 2-simplex: `f(gh)` is a composite of `fg` and
`h`.  The 2-simplex is the missing face of the associativity horn. -/
theorem QuasiCategory.comp_assoc (C : QuasiCategory) (f g h : C.mor)
    (hfg : C.Composable f g) (hgh : C.Composable g h) :
    ∃ σ : C.twoSimplex, C.sset.face 1 ⟨2, by omega⟩ σ = C.comp f g hfg ∧
      C.sset.face 1 ⟨0, by omega⟩ σ = h ∧
      C.sset.face 1 ⟨1, by omega⟩ σ =
        C.comp f (C.comp g h hgh) (C.composable_comp hfg hgh) := by
  have hk : InnerHorn 2 ⟨1, by omega⟩ := by
    constructor <;> decide
  let F := C.innerKan.fill 2 ⟨1, by omega⟩ hk (C.assocHorn f g h hfg hgh)
  have m0 : C.sset.face 2 ⟨0, by omega⟩ F.simplex = (C.compFiller g h hgh).simplex :=
    F.face_match ⟨0, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide))
  have m2 : C.sset.face 2 ⟨2, by omega⟩ F.simplex =
      (C.compFiller f (C.comp g h hgh) (C.composable_comp hfg hgh)).simplex :=
    F.face_match ⟨2, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide))
  have m3 : C.sset.face 2 ⟨3, by omega⟩ F.simplex = (C.compFiller f g hfg).simplex :=
    F.face_match ⟨3, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide))
  have i13 := C.identities.face_face 1 ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) F.simplex
  have i01 := C.identities.face_face 1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) F.simplex
  have i12 := C.identities.face_face 1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) F.simplex
  refine ⟨C.sset.face 2 ⟨1, by omega⟩ F.simplex, ?_, ?_, ?_⟩
  · exact i13.symm.trans (_root_.congrArg (C.sset.face 1 ⟨1, by omega⟩) m3)
  · exact i01.trans ((_root_.congrArg (C.sset.face 1 ⟨0, by omega⟩) m0).trans
      (C.compFiller_second g h hgh))
  · exact i12.symm.trans (_root_.congrArg (C.sset.face 1 ⟨1, by omega⟩) m2)

/-- The mapping spaces used by the adjunction interface are Kan complexes. -/
noncomputable def mapping_space_kan_pair (C : QuasiCategory) (M : MappingSpaceData C)
    (x y z : C.obj) :
    KanFillerProperty (M.map x y) × KanFillerProperty (M.map y z) :=
  ⟨M.kan x y, M.kan y z⟩

/-- The inner Kan structure that `NerveQuasiCategory` records. -/
theorem nerve_is_quasiCategory_prop (Cat : SmallCatData) (N : NerveQuasiCategory Cat) :
    Nonempty (InnerKanProperty N.nerveData.sset) :=
  ⟨N.innerKan⟩

/-! ## Pullbacks of fibrations -/

section Pullback

variable {S : SSetData.{u}} {T : SSetData.{v}} {U : SSetData.{w}}

/-- The pullback of `p : S → T` along `f : U → T`. -/
def pullbackSSet (p : SSetMap S T) (f : SSetMap U T) : SSetData.{max u w} where
  obj := fun n => {x : U.obj n × S.obj n // f.map n x.1 = p.map n x.2}
  face := fun n i x => ⟨(U.face n i x.1.1, S.face n i x.1.2), by
    show f.map n (U.face n i x.1.1) = p.map n (S.face n i x.1.2)
    rw [f.map_face, p.map_face, x.2]⟩
  degen := fun n i x => ⟨(U.degen n i x.1.1, S.degen n i x.1.2), by
    show f.map (n + 1) (U.degen n i x.1.1) = p.map (n + 1) (S.degen n i x.1.2)
    rw [f.map_degen, p.map_degen, x.2]⟩

/-- The projection of the pullback to `U`. -/
def pullbackFst (p : SSetMap S T) (f : SSetMap U T) : SSetMap (pullbackSSet p f) U where
  map := fun _ x => x.1.1
  map_face := fun _ _ _ => rfl
  map_degen := fun _ _ _ => rfl

/-- The projection of the pullback to `S`. -/
def pullbackSnd (p : SSetMap S T) (f : SSetMap U T) : SSetMap (pullbackSSet p f) S where
  map := fun _ x => x.1.2
  map_face := fun _ _ _ => rfl
  map_degen := fun _ _ _ => rfl

/-- The pullback satisfies the simplicial identities if `S` and `U` do. -/
theorem pullbackSSet_identities (p : SSetMap S T) (f : SSetMap U T)
    (hS : SimplicialIdentities S) (hU : SimplicialIdentities U) :
    SimplicialIdentities (pullbackSSet p f) where
  face_face := fun m i j h x => Subtype.ext
    (Prod.ext (hU.face_face m i j h x.1.1) (hS.face_face m i j h x.1.2))
  face_degen_self := fun n i x => Subtype.ext
    (Prod.ext (hU.face_degen_self n i x.1.1) (hS.face_degen_self n i x.1.2))
  face_degen_succ := fun n i x => Subtype.ext
    (Prod.ext (hU.face_degen_succ n i x.1.1) (hS.face_degen_succ n i x.1.2))
  face_degen_lt := fun n i j h x => Subtype.ext
    (Prod.ext (hU.face_degen_lt n i j h x.1.1) (hS.face_degen_lt n i j h x.1.2))
  face_degen_gt := fun n i j h x => Subtype.ext
    (Prod.ext (hU.face_degen_gt n i j h x.1.1) (hS.face_degen_gt n i j h x.1.2))
  degen_degen := fun n i j h x => Subtype.ext
    (Prod.ext (hU.degen_degen n i j h x.1.1) (hS.degen_degen n i j h x.1.2))

/-- If `p` lifts the fillers of the image of a horn in `S`, its pullback does so for
the horn in the pullback. -/
theorem pullback_lift (p : SSetMap S T) (f : SSetMap U T) (n : Nat) (k : Fin (n + 2))
    (horn : HornData (pullbackSSet p f) n k)
    (hp : ∀ t : HornFiller T n k ((horn.map (pullbackSnd p f)).map p),
      ∃ s : HornFiller S n k (horn.map (pullbackSnd p f)),
        p.map (n + 1) s.simplex = t.simplex)
    (t : HornFiller U n k (horn.map (pullbackFst p f))) :
    ∃ s : HornFiller (pullbackSSet p f) n k horn,
      (pullbackFst p f).map (n + 1) s.simplex = t.simplex := by
  obtain ⟨s, hs⟩ := hp
    { simplex := f.map (n + 1) t.simplex
      face_match := fun i hi => by
        rw [← f.map_face, t.face_match i hi]
        exact (horn.faces i hi).2 }
  exact ⟨{ simplex := ⟨(t.simplex, s.simplex), hs.symm⟩
           face_match := fun i hi => Subtype.ext
             (Prod.ext (t.face_match i hi) (s.face_match i hi)) }, rfl⟩

/-- Left fibrations are stable under pullback. -/
def left_fibration_pullback (p : LeftFibrationData S T) (f : SSetMap U T) :
    LeftFibrationData (pullbackSSet p.map f) U where
  map := pullbackFst p.map f
  lift := fun n k hk horn t =>
    pullback_lift p.map f n k horn (p.lift n k hk _) t

/-- Right fibrations are stable under pullback. -/
def right_fibration_pullback (p : RightFibrationData S T) (f : SSetMap U T) :
    RightFibrationData (pullbackSSet p.map f) U where
  map := pullbackFst p.map f
  lift := fun n k hk horn t =>
    pullback_lift p.map f n k horn (p.lift n k hk _) t

end Pullback

/-- Every left horn is either the 0-horn or an inner horn. -/
theorem left_horn_cases (n : Nat) (k : Fin (n + 2)) (h : LeftHorn n k) :
    k.val = 0 ∨ InnerHorn n k :=
  h

/-! ## The interval as a quasi-category -/

/-- The nerve of `0 < 1`, as a quasi-category. -/
noncomputable def intervalQuasiCategory : QuasiCategory.{0} where
  sset := intervalSSet
  identities := intervalSSet_identities
  innerKan := intervalInnerKan

/-- The vertex 0.  A chain is given by its number of zeros. -/
def intervalZero : intervalSSet.obj 0 := ⟨1, by decide⟩

/-- The vertex 1. -/
def intervalOne : intervalSSet.obj 0 := ⟨0, by decide⟩

/-- The morphism from 0 to 1. -/
def intervalEdge : intervalSSet.obj 1 := ⟨1, by decide⟩

/-- Its source is 0. -/
noncomputable def intervalEdge_source :
    Path (intervalQuasiCategory.source intervalEdge) intervalZero :=
  Path.stepChain (Subtype.ext (show dropVertex 1 1 = 1 by decide))

/-- Its target is 1. -/
noncomputable def intervalEdge_target :
    Path (intervalQuasiCategory.target intervalEdge) intervalOne :=
  Path.stepChain (Subtype.ext (show dropVertex 0 1 = 0 by decide))

/-- It isn't composable with itself. -/
theorem intervalEdge_not_composable :
    ¬ intervalQuasiCategory.Composable intervalEdge intervalEdge := by
  intro h
  have h1 : dropVertex 0 1 = dropVertex 1 1 := _root_.congrArg Subtype.val h.target_eq
  exact absurd h1 (by decide)

/-- There is at most one morphism between two vertices. -/
theorem interval_hom_eq {a b : intervalQuasiCategory.obj}
    (f g : intervalQuasiCategory.Hom a b) : f = g := by
  obtain ⟨⟨x, hx⟩, hx1, hx0⟩ := f
  obtain ⟨⟨y, hy⟩, hy1, hy0⟩ := g
  have h1 : dropVertex 1 x = dropVertex 1 y :=
    _root_.congrArg Subtype.val (hx1.trans hy1.symm)
  have h0 : dropVertex 0 x = dropVertex 0 y :=
    _root_.congrArg Subtype.val (hx0.trans hy0.symm)
  have h : x = y := by
    unfold dropVertex at h0 h1
    revert h0 h1
    repeat' split
    all_goals intros
    all_goals omega
  subst h
  rfl

/-- There is no morphism from 1 to 0. -/
theorem interval_no_hom_back :
    ¬ Nonempty (intervalQuasiCategory.Hom intervalOne intervalZero) := by
  rintro ⟨⟨⟨x, hx⟩, h1, h0⟩⟩
  have e1 : dropVertex 1 x = 0 := _root_.congrArg Subtype.val h1
  have e0 : dropVertex 0 x = 1 := _root_.congrArg Subtype.val h0
  unfold dropVertex at e0 e1
  revert e0 e1
  repeat' split
  all_goals intros
  all_goals omega

/-- Its homotopy category satisfies the category laws. -/
noncomputable def intervalHomotopyCategory : HomotopyCategoryData intervalQuasiCategory :=
  homotopyCategoryWithLaws intervalQuasiCategory
    (fun _ => Path.stepChain (interval_hom_eq _ _))
    (fun _ => Path.stepChain (interval_hom_eq _ _))
    (fun _ _ _ => Path.stepChain (interval_hom_eq _ _))

/-- No map from the interval to a point is a left fibration: the horn that would give
an inverse of the edge has no filler. -/
theorem interval_not_leftFibration :
    ¬ Nonempty (LeftFibrationData intervalSSet (discreteSSet Unit)) := by
  rintro ⟨p⟩
  obtain ⟨F, _⟩ := p.lift 1 ⟨0, by decide⟩ (Or.inl rfl) intervalOuterHorn
    { simplex := ()
      face_match := fun _ _ => rfl }
  exact intervalOuterHorn_no_filler ⟨F⟩

/-! ## Summary

We defined quasi-categories as inner Kan complexes, implemented composition
from inner horn fillers, recorded mapping spaces as Kan complexes, introduced a
minimal homotopy category data structure, and packaged left/right fibration
data.
-/

end Homotopy
end Path
end ComputationalPaths
