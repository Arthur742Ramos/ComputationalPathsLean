/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.Abel

/-!
# Path Homology for Chain Complexes

Homology in degree 1 of a complex `C₂ → C₁ → C₀` of abelian groups: cycles modulo boundaries, where
two cycles have the same class if their difference is a boundary.  The file proves that chain
homotopic maps agree on homology and that a short exact sequence of complexes
`0 → C → A ⊕ B → P → 0` gives an exact sequence `H(C) → H(A) × H(B) → H(P)`, the middle part of the
Mayer-Vietoris sequence.

The pointed sets of `HomologicalAlgebra` have no subtraction, so they can't express this relation.
`AbComplex3.toChainComplex3` forgets the group structure.

## Key Results

- `Homology`: quotient of cycles by boundaries for a 3-term chain complex
- `homologyMap`: induced map on homology from a chain map
- `homotopy_invariance`: chain-homotopic maps induce equal homology maps
- `mayerVietorisOfShortExact`: the Mayer-Vietoris sequence of a short exact sequence, exact in the
  middle
- `double_homology`: for `ℤ --2--> ℤ --> 0` two classes agree exactly if they have the same parity
- `double_not_homotopic`: the identity of that complex is not homotopic to zero

## References

- Hatcher, "Algebraic Topology", Sections 2.1 and 2.2
- Weibel, "An Introduction to Homological Algebra", Chapter 1
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace PathHomology

open HomologicalAlgebra

universe u

/-! ## Complexes of abelian groups -/

/-- A complex `C₂ → C₁ → C₀` of abelian groups. -/
structure AbComplex3 where
  /-- The group in degree 2. -/
  C₂ : Type u
  /-- The group in degree 1. -/
  C₁ : Type u
  /-- The group in degree 0. -/
  C₀ : Type u
  [ab₂ : AddCommGroup C₂]
  [ab₁ : AddCommGroup C₁]
  [ab₀ : AddCommGroup C₀]
  /-- The differential from degree 2 to degree 1. -/
  d₂ : C₂ →+ C₁
  /-- The differential from degree 1 to degree 0. -/
  d₁ : C₁ →+ C₀
  /-- The differential squares to zero. -/
  dd_zero : ∀ x, d₁ (d₂ x) = 0

attribute [instance] AbComplex3.ab₂ AbComplex3.ab₁ AbComplex3.ab₀

/-- Forget the group structure. -/
def AbComplex3.toChainComplex3 (C : AbComplex3.{u}) : ChainComplex3.{u} where
  C₂ := ⟨C.C₂, 0⟩
  C₁ := ⟨C.C₁, 0⟩
  C₀ := ⟨C.C₀, 0⟩
  d₂ := ⟨C.d₂, map_zero _⟩
  d₁ := ⟨C.d₁, map_zero _⟩
  dd_zero := C.dd_zero

/-- A chain map: homomorphisms that commute with the differentials. -/
structure AbChainMap3 (C D : AbComplex3.{u}) where
  /-- The map in degree 2. -/
  f₂ : C.C₂ →+ D.C₂
  /-- The map in degree 1. -/
  f₁ : C.C₁ →+ D.C₁
  /-- The map in degree 0. -/
  f₀ : C.C₀ →+ D.C₀
  /-- The square between degrees 2 and 1. -/
  comm₂₁ : ∀ x, f₁ (C.d₂ x) = D.d₂ (f₂ x)
  /-- The square between degrees 1 and 0. -/
  comm₁₀ : ∀ x, f₀ (C.d₁ x) = D.d₁ (f₁ x)

/-- The identity chain map. -/
def AbChainMap3.id (C : AbComplex3.{u}) : AbChainMap3 C C :=
  ⟨.id _, .id _, .id _, fun _ => rfl, fun _ => rfl⟩

/-- The zero chain map. -/
def AbChainMap3.zero (C D : AbComplex3.{u}) : AbChainMap3 C D :=
  ⟨0, 0, 0, fun _ => (map_zero _).symm, fun _ => (map_zero _).symm⟩

/-! ## Cycles and Boundaries -/

/-- Cycles in degree 1: elements of `ker d₁`. -/
abbrev Cycles (C : AbComplex3.{u}) : Type u :=
  C.d₁.ker

/-- Boundary elements viewed in the cycle set. -/
def boundaryToCycle (C : AbComplex3.{u}) (x : C.C₂) : Cycles C :=
  ⟨C.d₂ x, C.dd_zero x⟩

/-- Predicate asserting that a cycle is a boundary. -/
def isBoundary (C : AbComplex3.{u}) (x : Cycles C) : Prop :=
  ∃ z, boundaryToCycle C z = x

/-- Homology relation: two cycles are homologous if their difference is a boundary. -/
def HomologyRel (C : AbComplex3.{u}) : Cycles C → Cycles C → Prop :=
  fun x y => isBoundary C (x - y)

/-- Homology relation is reflexive. -/
theorem homologyRel_refl (C : AbComplex3.{u}) :
    ∀ x, HomologyRel C x x :=
  fun x => ⟨0, Subtype.ext ((map_zero C.d₂).trans (sub_self x.1).symm)⟩

/-- Homology relation is symmetric. -/
theorem homologyRel_symm (C : AbComplex3.{u}) :
    ∀ {x y}, HomologyRel C x y → HomologyRel C y x := by
  rintro x y ⟨z, hz⟩
  have hz' : C.d₂ z = x.1 - y.1 := _root_.congrArg Subtype.val hz
  refine ⟨-z, Subtype.ext ?_⟩
  show C.d₂ (-z) = y.1 - x.1
  rw [map_neg, hz', neg_sub]

/-- Homology relation is transitive. -/
theorem homologyRel_trans (C : AbComplex3.{u}) :
    ∀ {x y z}, HomologyRel C x y → HomologyRel C y z → HomologyRel C x z := by
  rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : C.d₂ a = x.1 - y.1 := _root_.congrArg Subtype.val ha
  have hb' : C.d₂ b = y.1 - z.1 := _root_.congrArg Subtype.val hb
  refine ⟨a + b, Subtype.ext ?_⟩
  show C.d₂ (a + b) = x.1 - z.1
  rw [map_add, ha', hb', sub_add_sub_cancel]

/-- Homology relation forms an equivalence. -/
theorem homologyRel_equiv (C : AbComplex3.{u}) : Equivalence (HomologyRel C) where
  refl := homologyRel_refl C
  symm := homologyRel_symm C
  trans := homologyRel_trans C

/-- The setoid of cycles modulo boundaries. -/
def homologySetoid (C : AbComplex3.{u}) : Setoid (Cycles C) where
  r := HomologyRel C
  iseqv := homologyRel_equiv C

/-- Homology of a 3-term path chain complex (degree 1). -/
def Homology (C : AbComplex3.{u}) : Type u :=
  Quotient (homologySetoid C)

/-- The class of a cycle. -/
def homologyClass (C : AbComplex3.{u}) (x : Cycles C) : Homology C :=
  Quotient.mk (homologySetoid C) x

/-- The zero homology class. -/
def homology_zero (C : AbComplex3.{u}) : Homology C :=
  homologyClass C 0

/-- Two cycles have the same class exactly if their difference is a boundary. -/
theorem homologyClass_eq_iff {C : AbComplex3.{u}} {x y : Cycles C} :
    homologyClass C x = homologyClass C y ↔ ∃ z, C.d₂ z = x.1 - y.1 :=
  ⟨fun h => (Quotient.exact h).imp fun _ hz => _root_.congrArg Subtype.val hz,
    fun ⟨z, hz⟩ => Quotient.sound ⟨z, Subtype.ext hz⟩⟩

/-- The class of a cycle is zero exactly if the cycle is a boundary. -/
theorem homologyClass_eq_zero_iff {C : AbComplex3.{u}} {x : Cycles C} :
    homologyClass C x = homology_zero C ↔ ∃ z, C.d₂ z = x.1 := by
  refine homologyClass_eq_iff.trans ?_
  show (∃ z, C.d₂ z = x.1 - 0) ↔ _
  rw [sub_zero]

/-- Addition of homology classes. -/
def homologyAdd (C : AbComplex3.{u}) : Homology C → Homology C → Homology C :=
  Quotient.map₂ (· + ·) (by
    rintro x x' ⟨a, ha⟩ y y' ⟨b, hb⟩
    have ha' : C.d₂ a = x.1 - x'.1 := _root_.congrArg Subtype.val ha
    have hb' : C.d₂ b = y.1 - y'.1 := _root_.congrArg Subtype.val hb
    refine ⟨a + b, Subtype.ext ?_⟩
    show C.d₂ (a + b) = x.1 + y.1 - (x'.1 + y'.1)
    rw [map_add, ha', hb', add_sub_add_comm])

/-! ## Induced Maps on Homology -/

/-- Map cycles along a chain map. -/
def mapCycles {C D : AbComplex3.{u}} (f : AbChainMap3 C D) : Cycles C → Cycles D :=
  fun x => ⟨f.f₁ x.1, by
    show D.d₁ (f.f₁ x.1) = 0
    rw [← f.comm₁₀, show C.d₁ x.1 = 0 from x.2, map_zero]⟩

/-- Boundary cycles map to boundaries under a chain map. -/
theorem mapCycles_isBoundary {C D : AbComplex3.{u}} (f : AbChainMap3 C D) {x : Cycles C}
    (hx : isBoundary C x) : isBoundary D (mapCycles f x) := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨f.f₂ z, Subtype.ext (f.comm₂₁ z).symm⟩

/-- The homology relation is respected by cycle maps. -/
theorem mapCycles_respects_rel {C D : AbComplex3.{u}} (f : AbChainMap3 C D)
    {x y : Cycles C} (h : HomologyRel C x y) :
    HomologyRel D (mapCycles f x) (mapCycles f y) := by
  obtain ⟨z, hz⟩ := mapCycles_isBoundary f h
  exact ⟨z, hz.trans (Subtype.ext (map_sub f.f₁ x.1 y.1))⟩

/-- Induced map on homology from a chain map. -/
def homologyMap {C D : AbComplex3.{u}} (f : AbChainMap3 C D) : Homology C → Homology D :=
  Quotient.map (mapCycles f) fun _ _ h => mapCycles_respects_rel f h

/-- The induced map is a homomorphism. -/
theorem homologyMap_add {C D : AbComplex3.{u}} (f : AbChainMap3 C D) (x y : Homology C) :
    homologyMap f (homologyAdd C x y) = homologyAdd D (homologyMap f x) (homologyMap f y) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact _root_.congrArg (homologyClass D) (Subtype.ext (map_add f.f₁ x.1 y.1))

/-! ## Chain Homotopy and Invariance -/

/-- A chain homotopy from `g` to `f`: maps `h` of degree 1 with `f - g = d h + h d` in every
degree (Hatcher, Section 2.1). -/
structure ChainHomotopy3 {C D : AbComplex3.{u}} (f g : AbChainMap3 C D) where
  /-- The map from degree 0 to degree 1. -/
  h₀ : C.C₀ →+ D.C₁
  /-- The map from degree 1 to degree 2. -/
  h₁ : C.C₁ →+ D.C₂
  /-- The equation in degree 0. -/
  homotopy_low : ∀ x, f.f₀ x - g.f₀ x = D.d₁ (h₀ x)
  /-- The equation in degree 1. -/
  homotopy_mid : ∀ x, f.f₁ x - g.f₁ x = D.d₂ (h₁ x) + h₀ (C.d₁ x)
  /-- The equation in degree 2, where the complexes stop. -/
  homotopy_high : ∀ x, f.f₂ x - g.f₂ x = h₁ (C.d₂ x)

/-- Every chain map is homotopic to itself. -/
def ChainHomotopy3.refl {C D : AbComplex3.{u}} (f : AbChainMap3 C D) : ChainHomotopy3 f f where
  h₀ := 0
  h₁ := 0
  homotopy_low := fun x => (sub_self _).trans (map_zero _).symm
  homotopy_mid := fun x => (sub_self _).trans (by
    show 0 = D.d₂ 0 + 0
    rw [map_zero, add_zero])
  homotopy_high := fun x => sub_self _

/-- Chain-homotopic maps induce the same homology map. -/
theorem homotopy_invariance {C D : AbComplex3.{u}} {f g : AbChainMap3 C D}
    (h : ChainHomotopy3 f g) : homologyMap f = homologyMap g := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine Quotient.sound ⟨h.h₁ x.1, Subtype.ext ?_⟩
    show D.d₂ (h.h₁ x.1) = f.f₁ x.1 - g.f₁ x.1
    rw [h.homotopy_mid, show C.d₁ x.1 = 0 from x.2, map_zero, add_zero]

/-! ## Mayer-Vietoris Sequence -/

/-- The part `H(C) → H(A) × H(B) → H(P)` of a Mayer-Vietoris sequence: two homomorphisms, exact in
the middle. -/
structure MayerVietorisSequence (C A B P : AbComplex3.{u}) where
  /-- The map H(C) -> H(A) x H(B). -/
  connecting : Homology C → Homology A × Homology B
  /-- The map H(A) x H(B) -> H(P). -/
  fold : Homology A × Homology B → Homology P
  /-- The first map is a homomorphism. -/
  connecting_add : ∀ x y, connecting (homologyAdd C x y) =
    (homologyAdd A (connecting x).1 (connecting y).1,
      homologyAdd B (connecting x).2 (connecting y).2)
  /-- The second map is a homomorphism. -/
  fold_add : ∀ x y, fold (homologyAdd A x.1 y.1, homologyAdd B x.2 y.2) =
    homologyAdd P (fold x) (fold y)
  /-- Exactness at the middle term: the kernel of the second map is the image of the first. -/
  exact_at_pieces : ∀ y, fold y = homology_zero P ↔ ∃ x, connecting x = y

/-- The composite of the two maps of a Mayer-Vietoris sequence is zero. -/
theorem mvExactAtPieces {C A B P : AbComplex3.{u}} (seq : MayerVietorisSequence C A B P)
    (x : Homology C) : seq.fold (seq.connecting x) = homology_zero P :=
  (seq.exact_at_pieces _).2 ⟨x, rfl⟩

/-- A short exact sequence of complexes `0 → C → A ⊕ B → P → 0`, given by maps `a`, `b` out of `C`
and `j`, `k` into `P`.  The second map is `(x, y) ↦ j x - k y`.  The conditions are those that the
exactness of homology in degree 1 needs. -/
structure MayerVietorisSquare (C A B P : AbComplex3.{u}) where
  /-- The map `C → A`. -/
  a : AbChainMap3 C A
  /-- The map `C → B`. -/
  b : AbChainMap3 C B
  /-- The map `A → P`. -/
  j : AbChainMap3 A P
  /-- The map `B → P`. -/
  k : AbChainMap3 B P
  /-- The square commutes in degree 1. -/
  commutes : ∀ x, j.f₁ (a.f₁ x) = k.f₁ (b.f₁ x)
  /-- In degree 0 the first map is injective. -/
  injective₀ : ∀ x, a.f₀ x = 0 → b.f₀ x = 0 → x = 0
  /-- In degree 1 the kernel of the second map is the image of the first. -/
  exact₁ : ∀ x y, j.f₁ x = k.f₁ y → ∃ z, a.f₁ z = x ∧ b.f₁ z = y
  /-- In degree 2 the second map is surjective. -/
  surjective₂ : ∀ w, ∃ x y, j.f₂ x - k.f₂ y = w

/-- **The Mayer-Vietoris sequence of a short exact sequence of complexes**, exact at
`H(A) × H(B)` (Hatcher, Section 2.2). -/
def mayerVietorisOfShortExact {C A B P : AbComplex3.{u}} (S : MayerVietorisSquare C A B P) :
    MayerVietorisSequence C A B P where
  connecting := fun x => (homologyMap S.a x, homologyMap S.b x)
  fold := fun q => Quotient.map₂ (fun x y => mapCycles S.j x - mapCycles S.k y) (by
    intro x x' hx y y' hy
    obtain ⟨z, hz⟩ := mapCycles_respects_rel S.j hx
    obtain ⟨w, hw⟩ := mapCycles_respects_rel S.k hy
    have hz' : P.d₂ z = S.j.f₁ x.1 - S.j.f₁ x'.1 := _root_.congrArg Subtype.val hz
    have hw' : P.d₂ w = S.k.f₁ y.1 - S.k.f₁ y'.1 := _root_.congrArg Subtype.val hw
    refine ⟨z - w, Subtype.ext ?_⟩
    show P.d₂ (z - w) = S.j.f₁ x.1 - S.k.f₁ y.1 - (S.j.f₁ x'.1 - S.k.f₁ y'.1)
    rw [map_sub, hz', hw']; abel) q.1 q.2
  connecting_add := fun x y =>
    Prod.ext (homologyMap_add S.a x y) (homologyMap_add S.b x y)
  fold_add := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        induction x' using Quotient.inductionOn with
        | _ x' =>
          induction y' using Quotient.inductionOn with
          | _ y' =>
            refine _root_.congrArg (homologyClass P) (Subtype.ext ?_)
            show S.j.f₁ (x.1 + x'.1) - S.k.f₁ (y.1 + y'.1) =
              S.j.f₁ x.1 - S.k.f₁ y.1 + (S.j.f₁ x'.1 - S.k.f₁ y'.1)
            rw [map_add, map_add]; abel
  exact_at_pieces := by
    rintro ⟨x, y⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        constructor
        · intro h
          have h' : homologyClass P (mapCycles S.j x - mapCycles S.k y) = homology_zero P := h
          obtain ⟨w, hw⟩ := homologyClass_eq_zero_iff.1 h'
          have hw' : P.d₂ w = S.j.f₁ x.1 - S.k.f₁ y.1 := hw
          obtain ⟨u, v, huv⟩ := S.surjective₂ w
          -- move both cycles by boundaries until they agree in `P`
          have e : S.j.f₁ (x.1 - A.d₂ u) = S.k.f₁ (y.1 - B.d₂ v) := by
            have h₁ : P.d₂ (S.j.f₂ u) - P.d₂ (S.k.f₂ v) = S.j.f₁ x.1 - S.k.f₁ y.1 := by
              rw [← map_sub, huv, hw']
            rw [map_sub, map_sub, S.j.comm₂₁, S.k.comm₂₁]
            have h₂ := sub_eq_zero.2 h₁
            rw [← sub_eq_zero]
            rw [← neg_eq_zero] at h₂
            rw [← h₂]; abel
          obtain ⟨z, hz₁, hz₂⟩ := S.exact₁ _ _ e
          have hz : C.d₁ z = 0 := by
            apply S.injective₀
            · rw [S.a.comm₁₀, hz₁, map_sub, A.dd_zero, show A.d₁ x.1 = 0 from x.2, sub_zero]
            · rw [S.b.comm₁₀, hz₂, map_sub, B.dd_zero, show B.d₁ y.1 = 0 from y.2, sub_zero]
          refine ⟨homologyClass C ⟨z, hz⟩, Prod.ext ?_ ?_⟩
          · refine homologyClass_eq_iff.2 ⟨-u, ?_⟩
            show A.d₂ (-u) = S.a.f₁ z - x.1
            rw [hz₁, map_neg]; abel
          · refine homologyClass_eq_iff.2 ⟨-v, ?_⟩
            show B.d₂ (-v) = S.b.f₁ z - y.1
            rw [hz₂, map_neg]; abel
        · rintro ⟨q, hq⟩
          rw [← hq]
          induction q using Quotient.inductionOn with
          | _ z =>
            refine homologyClass_eq_zero_iff.2 ⟨0, ?_⟩
            show P.d₂ 0 = S.j.f₁ (S.a.f₁ z.1) - S.k.f₁ (S.b.f₁ z.1)
            rw [S.commutes, sub_self, map_zero]

/-! ## An example -/

/-- The complex `ℤ → ℤ → 0` whose first map is multiplication by 2. -/
def doubleComplex : AbComplex3.{0} where
  C₂ := Int
  C₁ := Int
  C₀ := PUnit
  d₂ := AddMonoidHom.mk' (fun x : Int => 2 * x) (fun a b => Int.mul_add 2 a b)
  d₁ := 0
  dd_zero := fun _ => rfl

/-- The class of an integer. -/
def doubleClass (n : Int) : Homology doubleComplex :=
  homologyClass doubleComplex ⟨n, rfl⟩

/-- **Two integers have the same class exactly if they have the same parity**, so the homology has
two elements. -/
theorem double_homology (m n : Int) : doubleClass m = doubleClass n ↔ m % 2 = n % 2 := by
  refine homologyClass_eq_iff.trans ?_
  show (∃ z : Int, 2 * z = m - n) ↔ _
  constructor
  · rintro ⟨z, hz⟩; omega
  · intro h; exact ⟨(m - n) / 2, by omega⟩

/-- The classes of 1 and 3 agree, though neither is a boundary. -/
noncomputable def double_one_three : ComputationalPaths.Path (doubleClass 1) (doubleClass 3) :=
  ComputationalPaths.Path.stepChain ((double_homology 1 3).2 (by decide))

/-- The identity of this complex is not homotopic to the zero map. -/
theorem double_not_homotopic :
    IsEmpty (ChainHomotopy3 (AbChainMap3.id doubleComplex)
      (AbChainMap3.zero doubleComplex doubleComplex)) := by
  refine ⟨fun h => ?_⟩
  have h₁ := congrFun (homotopy_invariance h) (doubleClass 1)
  have h₂ : doubleClass 1 = doubleClass 0 := h₁
  exact absurd ((double_homology 1 0).1 h₂) (by decide)

end PathHomology
end Homotopy
end Path
end ComputationalPaths
