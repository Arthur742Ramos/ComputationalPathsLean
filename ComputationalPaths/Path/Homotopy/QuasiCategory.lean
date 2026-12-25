/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.KanComplex
import ComputationalPaths.Path.Homotopy.NerveRealization
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Quasi-categories and inner Kan complexes

This module introduces quasi-categories as simplicial sets with inner horn
fillers. We package composition via the inner horn Lambda^2_1, build the homotopy
category, say what mapping spaces have to satisfy in low dimensions, and define
left/right fibration data. The examples are nerves of small categories, in
particular of `0 < 1`.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `QuasiCategory` | Quasi-categories as inner Kan complexes |
| `QuasiCategory.comp` | Composition via inner horn fillers |
| `QuasiCategory.comp_assoc` | Composition is associative up to a 2-simplex |
| `QuasiCategory.compositionSystem` | The horns `Λ²₁`, `Λ³₁` and `Λ³₂` as rules for composites |
| `HomotopyCategoryData` | Edges up to homotopy, with composition and the category laws |
| `homotopyCategoryLaws` | Every quasi-category has a homotopy category |
| `MappingSpaceData` | Kan complexes with the edges as vertices and homotopies as edges |
| `nerveQuasiCategory` | The nerve of a small category is a quasi-category |
| `nerve_homotopic_iff` | In a nerve, homotopic edges are equal |
| `LeftFibrationData` | Left fibration horn lifting |
| `RightFibrationData` | Right fibration horn lifting |
| `left_fibration_pullback` | Left fibrations are stable under pullback |
| `intervalQuasiCategory` | The nerve of `0 < 1`, which has no morphism from 1 to 0 |

## References

- Joyal, "Quasi-categories and Kan complexes"
- Lurie, "Higher Topos Theory"
- Goerss & Jardine, "Simplicial Homotopy Theory"
-/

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
    simp only [ei, ej, e2]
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

/-! ## Composition up to homotopy -/

namespace QuasiCategory

variable (C : QuasiCategory.{u})

/-- Three triangles that fit together as the faces `d₀`, `d₂`, `d₃` of a 3-simplex are the
faces of one: the horn `Λ³₁`. -/
theorem fill_three_one (α β γ : C.twoSimplex)
    (h02 : C.sset.face 1 ⟨0, by omega⟩ β = C.sset.face 1 ⟨1, by omega⟩ α)
    (h03 : C.sset.face 1 ⟨0, by omega⟩ γ = C.sset.face 1 ⟨2, by omega⟩ α)
    (h23 : C.sset.face 1 ⟨2, by omega⟩ γ = C.sset.face 1 ⟨2, by omega⟩ β) :
    ∃ ω : C.sset.obj 3, C.sset.face 2 ⟨0, by omega⟩ ω = α ∧
      C.sset.face 2 ⟨2, by omega⟩ ω = β ∧ C.sset.face 2 ⟨3, by omega⟩ ω = γ := by
  let horn : HornData C.sset 2 ⟨1, by omega⟩ :=
    { faces := fun i _ => if i.val = 0 then α else if i.val = 2 then β else γ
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
        · simp only [ei, ej, e20]; exact h02
        · simp only [ei, ej, e30, e32]; exact h03
        · simp only [ei, ej, e20, e30, e32]; exact h23 }
  have hk : InnerHorn 2 ⟨1, by omega⟩ := by constructor <;> decide
  let F := C.innerKan.fill 2 ⟨1, by omega⟩ hk horn
  exact ⟨F.simplex,
    F.face_match ⟨0, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide)),
    F.face_match ⟨2, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide)),
    F.face_match ⟨3, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide))⟩

/-- Three triangles that fit together as the faces `d₀`, `d₁`, `d₃` of a 3-simplex are the
faces of one: the horn `Λ³₂`. -/
theorem fill_three_two (α β γ : C.twoSimplex)
    (h01 : C.sset.face 1 ⟨0, by omega⟩ β = C.sset.face 1 ⟨0, by omega⟩ α)
    (h03 : C.sset.face 1 ⟨0, by omega⟩ γ = C.sset.face 1 ⟨2, by omega⟩ α)
    (h13 : C.sset.face 1 ⟨1, by omega⟩ γ = C.sset.face 1 ⟨2, by omega⟩ β) :
    ∃ ω : C.sset.obj 3, C.sset.face 2 ⟨0, by omega⟩ ω = α ∧
      C.sset.face 2 ⟨1, by omega⟩ ω = β ∧ C.sset.face 2 ⟨3, by omega⟩ ω = γ := by
  let horn : HornData C.sset 2 ⟨2, by omega⟩ :=
    { faces := fun i _ => if i.val = 0 then α else if i.val = 1 then β else γ
      compat := by
        intro i j hi hj hij
        have hi1 : i.val ≠ 2 := fun e => hi (Fin.ext e)
        have hj1 : j.val ≠ 2 := fun e => hj (Fin.ext e)
        have hj4 : j.val < 4 := j.2
        have e10 : ¬ (1 : Nat) = 0 := by decide
        have e30 : ¬ (3 : Nat) = 0 := by decide
        have e31 : ¬ (3 : Nat) = 1 := by decide
        have hcases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 3) ∨
            (i.val = 1 ∧ j.val = 3) := by omega
        rcases hcases with ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩
        · simp only [ei, ej, e10]; exact h01
        · simp only [ei, ej, e30, e31]; exact h03
        · simp only [ei, ej, e10, e30, e31]; exact h13 }
  have hk : InnerHorn 2 ⟨2, by omega⟩ := by constructor <;> decide
  let F := C.innerKan.fill 2 ⟨2, by omega⟩ hk horn
  exact ⟨F.simplex,
    F.face_match ⟨0, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide)),
    F.face_match ⟨1, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide)),
    F.face_match ⟨3, by omega⟩ (fun e => absurd (_root_.congrArg Fin.val e) (by decide))⟩

/-- `h` is a composite of `f` and `g`: there is a 2-simplex with first edge `f`, second edge
`g` and long edge `h`. -/
def IsComposite (f g h : C.mor) : Prop :=
  ∃ σ : C.twoSimplex, C.sset.face 1 ⟨2, by omega⟩ σ = f ∧
    C.sset.face 1 ⟨0, by omega⟩ σ = g ∧ C.sset.face 1 ⟨1, by omega⟩ σ = h

/-- The chosen composite is a composite. -/
theorem isComposite_comp (f g : C.mor) (hfg : C.Composable f g) :
    C.IsComposite f g (C.comp f g hfg) :=
  ⟨_, C.compFiller_first f g hfg, C.compFiller_second f g hfg, rfl⟩

/-- Composites of edges in a quasi-category satisfy the rules of a `CompositionSystem`. -/
noncomputable def compositionSystem : CompositionSystem C.obj C.mor where
  src := C.source
  tgt := C.target
  idn := C.id
  IsComp := C.IsComposite
  src_idn := C.source_id
  tgt_idn := C.target_id
  ends := by
    rintro f g h ⟨σ, rfl, rfl, rfl⟩
    exact ⟨C.identities.face_face 0 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) σ,
      (C.identities.face_face 0 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) σ).symm,
      C.identities.face_face 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) σ⟩
  exists_comp := fun f g h => ⟨_, C.isComposite_comp f g ⟨h⟩⟩
  idn_comp := fun f => ⟨C.sset.degen 1 ⟨0, by omega⟩ f,
    C.identities.face_degen_gt 0 ⟨2, by omega⟩ ⟨0, by omega⟩ (by decide) f,
    C.identities.face_degen_self 1 ⟨0, by omega⟩ f,
    C.identities.face_degen_succ 1 ⟨0, by omega⟩ f⟩
  comp_idn := fun f => ⟨C.sset.degen 1 ⟨1, by omega⟩ f,
    C.identities.face_degen_succ 1 ⟨1, by omega⟩ f,
    C.identities.face_degen_lt 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) f,
    C.identities.face_degen_self 1 ⟨1, by omega⟩ f⟩
  assoc_right := by
    rintro f g h fg gh x ⟨γ, γ2, γ0, γ1⟩ ⟨α, α2, α0, α1⟩ ⟨β, β2, β0, β1⟩
    obtain ⟨ω, h0, h2, h3⟩ := C.fill_three_one α β γ (β0.trans α1.symm) (γ0.trans α2.symm)
      (γ2.trans β2.symm)
    refine ⟨C.sset.face 2 ⟨1, by omega⟩ ω, ?_, ?_, ?_⟩
    · exact (C.identities.face_face 1 ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) ω).symm.trans
        ((_root_.congrArg _ h3).trans γ1)
    · exact (C.identities.face_face 1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) ω).trans
        ((_root_.congrArg _ h0).trans α0)
    · exact (C.identities.face_face 1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) ω).symm.trans
        ((_root_.congrArg _ h2).trans β1)
  assoc_left := by
    rintro f g h fg gh x ⟨γ, γ2, γ0, γ1⟩ ⟨α, α2, α0, α1⟩ ⟨β, β2, β0, β1⟩
    obtain ⟨ω, h0, h1, h3⟩ := C.fill_three_two α β γ (β0.trans α0.symm) (γ0.trans α2.symm)
      (γ1.trans β2.symm)
    refine ⟨C.sset.face 2 ⟨2, by omega⟩ ω, ?_, ?_, ?_⟩
    · exact (C.identities.face_face 1 ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) ω).symm.trans
        ((_root_.congrArg _ h3).trans γ2)
    · exact (C.identities.face_face 1 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) ω).trans
        ((_root_.congrArg _ h0).trans α1)
    · exact (C.identities.face_face 1 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) ω).trans
        ((_root_.congrArg _ h1).trans β1)

/-- Two edges are homotopic: there is a 2-simplex with sides `f`, an identity, and `g`. -/
def Homotopic (f g : C.mor) : Prop := C.compositionSystem.Homotopic f g

end QuasiCategory

/-! ## Mapping spaces -/

/-- Mapping space data for a quasi-category, valued in Kan complexes.  The vertices of
`Map(x, y)` are the edges from `x` to `y`, and two of them are joined by an edge exactly when
they are homotopic.  Nothing is recorded about the simplices of dimension 2 and more. -/
structure MappingSpaceData.{u_1, u_2} (C : QuasiCategory.{u_1}) where
  /-- Mapping space simplicial set. -/
  map : C.obj → C.obj → SSetData.{u_2}
  /-- The simplicial identities. -/
  identities : ∀ x y : C.obj, SimplicialIdentities (map x y)
  /-- Each mapping space is a Kan complex. -/
  kan : ∀ x y : C.obj, KanFillerProperty (map x y)
  /-- Vertices are edges of `C` from `x` to `y`. -/
  vertices : ∀ x y : C.obj, SimpleEquiv ((map x y).obj 0) (C.Hom x y)
  /-- Edges join homotopic vertices. -/
  edges : ∀ (x y : C.obj) (v w : (map x y).obj 0),
    (∃ e : (map x y).obj 1, (map x y).face 0 ⟨1, by omega⟩ e = v ∧
      (map x y).face 0 ⟨0, by omega⟩ e = w) ↔
    C.Homotopic ((vertices x y).toFun v).1 ((vertices x y).toFun w).1

namespace MappingSpaceData

variable {C : QuasiCategory}

/-- Map(x,y) as a simplicial set. -/
abbrev Map (M : MappingSpaceData C) (x y : C.obj) : SSetData :=
  M.map x y

/-- The mapping space Map(x,y) is Kan. -/
  noncomputable def mapIsKan (M : MappingSpaceData C) (x y : C.obj) :
      KanFillerProperty (Map M x y) :=
    M.kan x y

/-- If there is no edge from `x` to `y`, the mapping space is empty in every dimension. -/
theorem map_empty (M : MappingSpaceData C) {x y : C.obj} (h : ¬ Nonempty (C.Hom x y)) :
    ∀ n, ¬ Nonempty ((M.map x y).obj n)
  | 0, ⟨v⟩ => h ⟨(M.vertices x y).toFun v⟩
  | n + 1, ⟨σ⟩ => M.map_empty h n ⟨(M.map x y).face n ⟨0, by omega⟩ σ⟩

end MappingSpaceData

/-! ## Homotopy category data -/

/-- The operations of a homotopy category of `C`, before the category laws: morphisms are
represented by edges of `C`, and the class of a composite is the composite of the classes. -/
structure RawHomotopyCategoryData.{u_1, u_2} (C : QuasiCategory.{u_1}) where
  /-- Morphisms. -/
  hom : C.obj → C.obj → Type u_2
  /-- The class of an edge. -/
  cls : {a b : C.obj} → C.Hom a b → hom a b
  /-- Identities. -/
  id : (a : C.obj) → hom a a
  /-- Composition. -/
  comp : {a b c : C.obj} → hom a b → hom b c → hom a c
  /-- The degenerate edge represents the identity. -/
  cls_id : ∀ a : C.obj, cls ⟨C.id a, C.source_id a, C.target_id a⟩ = id a
  /-- A 2-simplex with edges `f`, `g`, `h` gives `[h] = [f][g]`. -/
  cls_comp : ∀ {a b c : C.obj} (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom a c),
    C.IsComposite f.1 g.1 h.1 → cls h = comp (cls f) (cls g)

/-- The objects are those of `C`. -/
def RawHomotopyCategoryData.obj {C : QuasiCategory.{u}} (_ : RawHomotopyCategoryData.{u, v} C) :
    Type u := C.obj

/-- The homotopy category of `C`: a category whose morphisms are the edges of `C` up to
homotopy.  The laws are path witnesses. -/
structure HomotopyCategoryData.{u_1, u_2} (C : QuasiCategory.{u_1}) extends
    RawHomotopyCategoryData.{u_1, u_2} C where
  /-- Every morphism is the class of an edge. -/
  cls_surjective : ∀ {a b} (x : hom a b), ∃ f : C.Hom a b, cls f = x
  /-- Two edges have the same class exactly when they are homotopic. -/
  cls_eq_iff : ∀ {a b} (f g : C.Hom a b), cls f = cls g ↔ C.Homotopic f.1 g.1
  /-- Left identity law as a computational path. -/
  id_comp : ∀ {a b} (f : hom a b), Path (comp (id a) f) f
  /-- Right identity law as a computational path. -/
  comp_id : ∀ {a b} (f : hom a b), Path (comp f (id b)) f
  /-- Associativity law as a computational path. -/
  comp_assoc : ∀ {a b c d} (f : hom a b) (g : hom b c) (h : hom c d),
    Path (comp (comp f g) h) (comp f (comp g h))

/-- The operations of the homotopy category of a quasi-category: morphisms are homotopy
classes of edges, and the composite of two classes is the class of any composite. -/
noncomputable def homotopyCategory (C : QuasiCategory.{u}) : RawHomotopyCategoryData.{u, u} C where
  hom := C.compositionSystem.HoHom
  cls := CompositionSystem.cls (S := C.compositionSystem)
  id := C.compositionSystem.homotopyCategory.id
  comp := CompositionSystem.hoComp
  cls_id := fun _ => rfl
  cls_comp := fun _ _ _ H => CompositionSystem.cls_of_isComp H

/-- The homotopy category from its operations and proofs of the three laws.  The laws hold for
every quasi-category, see `homotopyCategoryLaws`. -/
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
  cls_surjective := fun x => by
    induction x using Quotient.ind with | _ f => exact ⟨f, rfl⟩
  cls_eq_iff := fun f g => CompositionSystem.cls_eq_iff (S := C.compositionSystem) f g
  id_comp := id_comp
  comp_id := comp_id
  comp_assoc := comp_assoc

/-- Every quasi-category has a homotopy category (Boardman and Vogt).  The laws come from
fillers of the horns `Λ³₁` and `Λ³₂`. -/
noncomputable def homotopyCategoryLaws (C : QuasiCategory.{u}) : HomotopyCategoryData.{u, u} C :=
  homotopyCategoryWithLaws C
    (fun f => Path.stepChain (C.compositionSystem.homotopyCategory.id_comp f))
    (fun f => Path.stepChain (C.compositionSystem.homotopyCategory.comp_id f))
    (fun f g h => Path.stepChain (C.compositionSystem.homotopyCategory.comp_assoc f g h))

/-! ## Nerves as quasi-categories -/

/-- A nerve of a small category as a quasi-category. -/
structure NerveQuasiCategory.{u_1, u_2} (C : SmallCatData.{u_1}) where
  /-- Nerve data. -/
  nerveData : AbstractNerveData.{u_1, u_2} C
  /-- The simplicial identities. -/
  identities : SimplicialIdentities nerveData.sset
  /-- The nerve satisfies the inner Kan condition. -/
  innerKan : InnerKanProperty nerveData.sset

/-- Every nerve of a small category satisfies the simplicial identities and fills inner
horns. -/
def NerveQuasiCategory.ofNerve {C : SmallCatData.{u}} (N : AbstractNerveData.{u, v} C) :
    NerveQuasiCategory C where
  nerveData := N
  identities := N.identities
  innerKan := N.innerKan

/-- The nerve as a quasi-category. -/
def NerveQuasiCategory.toQuasiCategory {C : SmallCatData} (N : NerveQuasiCategory C) :
    QuasiCategory where
  sset := N.nerveData.sset
  identities := N.identities
  innerKan := N.innerKan

/-- The simplicial set of composable chains as a quasi-category. -/
def nerveQuasiCategory (C : SmallCatData.{u}) : QuasiCategory.{u} where
  sset := nerve C
  identities := nerve_identities C
  innerKan := nerveInnerKan C

/-- In a nerve, homotopic edges are equal. -/
theorem nerve_homotopic_iff {C : SmallCatData.{u}} (e e' : (nerve C).obj 1) :
    (nerveQuasiCategory C).Homotopic e e' ↔ e = e' := by
  constructor
  · intro h
    obtain ⟨a, b, f, ⟨⟩⟩ := e
    obtain ⟨a', b', f', ⟨⟩⟩ := e'
    have ha : a' = a := _root_.congrArg Sigma.fst h.src_eq
    have hb : b' = b := _root_.congrArg Sigma.fst h.tgt_eq
    subst ha
    subst hb
    have hf : f' = C.comp f (C.id b') := (nerve_isComp_iff f (C.id b') f').mp h
    rw [hf, C.comp_id]
  · rintro rfl
    exact CompositionSystem.Homotopic.refl _

/-- The mapping spaces of a nerve are the sets of morphisms, as discrete simplicial sets. -/
def nerveMappingSpaces (C : SmallCatData.{u}) :
    MappingSpaceData.{u, u} (nerveQuasiCategory C) where
  map := fun x y => discreteSSet ((nerveQuasiCategory C).Hom x y)
  identities := fun _ _ => discreteSSet_identities _
  kan := fun _ _ => discreteKan _
  vertices := fun _ _ =>
    { toFun := fun f => f, invFun := fun f => f, left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  edges := fun x y v w => by
    refine Iff.trans ?_ (nerve_homotopic_iff v.1 w.1).symm
    constructor
    · rintro ⟨e, he, he'⟩
      exact _root_.congrArg Subtype.val ((show e = v from he).symm.trans he')
    · intro h
      exact ⟨v, rfl, Subtype.ext h⟩

/-- The homotopy category of a nerve has the morphisms of the category: two morphisms with the
same class are equal. -/
theorem nerve_homotopyCategory_faithful (C : SmallCatData.{u})
    {a b : (nerveQuasiCategory C).obj} (f g : (nerveQuasiCategory C).Hom a b)
    (h : (homotopyCategoryLaws (nerveQuasiCategory C)).cls f =
      (homotopyCategoryLaws (nerveQuasiCategory C)).cls g) : f = g :=
  Subtype.ext ((nerve_homotopic_iff _ _).mp
    (((homotopyCategoryLaws (nerveQuasiCategory C)).cls_eq_iff f g).mp h))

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

/-- Its homotopy category. -/
noncomputable def intervalHomotopyCategory : HomotopyCategoryData intervalQuasiCategory :=
  homotopyCategoryLaws intervalQuasiCategory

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
from inner horn fillers, built the homotopy category, tied mapping spaces to the
edges and their homotopies, and packaged left/right fibration data.
-/

end Homotopy
end Path
end ComputationalPaths
