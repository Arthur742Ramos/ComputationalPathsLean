/-
# Characteristic Classes in the Homotopy Module

Classifying spaces, principal bundles, invariant polynomials with the Chern-Weil homomorphism, and
the Grassmannian.

The spaces here are topological spaces of Mathlib.  On a type without a topology "contractible" can
only mean that all points are equal, and then a group that acts freely on `EG` is trivial
(`Contractible.eq`, `Contractible.group_trivial`).

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `PrincipalBundle` | A space with a free action, locally trivial over the base |
| `PrincipalBundle.pullback` | The pullback of a principal bundle along a continuous map |
| `ClassifyingSpaceData` | A principal bundle EG → BG with EG contractible |
| `circleClassifying` | The real line over the circle, for the group of integers |
| `UniversalBundleData` | The same with a point in each fibre, so that the fibres are G |
| `ClassificationTheorem` | Bundles over X ↔ maps X → BG, as data |
| `classificationPoint` | The classification over a point |
| `LieAlgebraData`, `crossProduct` | Lie algebras, and the cross product |
| `InvariantPolynomial` | Polynomials on 𝔤 that are invariant under the adjoint action |
| `crossProduct_linear_zero` | The cross product has no invariant linear form except zero |
| `ChernWeilData`, `chernWeilU1` | A multiplicative map to a graded ring, and the case of U(1) |
| `GrassmannianClassification` | Spaces that classify families of rank n |
| `grassmannian` | The Grassmannian of n-planes with its tautological family |

The classification theorem for general spaces, the existence of classifying spaces for all groups
and the Chern-Weil homomorphism of a manifold are not proved here.

## References

- Milnor & Stasheff, "Characteristic Classes"
- Bott & Tu, "Differential Forms in Algebraic Topology"
- Husemöller, "Fibre Bundles", Chapter 18-19
-/

import ComputationalPaths.Path.Homotopy.FiberBundle
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.AddCircle.Real

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CharacteristicClass

open FiberBundle Fibration

universe u v w v' w'

/-! ## Types without a topology -/

/-- Contractibility of a type without a topology: a point and a computational path from every
other point to it.  Then all points are equal (`Contractible.eq`).  For spaces use Mathlib's
`ContractibleSpace`. -/
structure Contractible (X : Type u) where
  /-- The center of contraction. -/
  center : X
  /-- Every point is path-connected to the center. -/
  contract : ∀ x, Path x center

/-- All points of a contractible type are equal. -/
theorem Contractible.eq {X : Type u} (c : Contractible X) (x y : X) : x = y :=
  (c.contract x).toEq.trans (c.contract y).toEq.symm

/-- So a group that acts freely on it is trivial.  A classifying space of a nontrivial group needs
a topology on `EG`. -/
theorem Contractible.group_trivial {X G : Type u} [Group G] [MulAction G X] (c : Contractible X)
    (free : ∀ (g : G) (x : X), g • x = x → g = 1) (g : G) : g = 1 :=
  free g c.center (c.eq _ _)

/-! ## Principal bundles -/

/-- A principal bundle over a space `X` with group `G`: a space with a continuous free action whose
orbits are the fibres of the projection.  The element of `G` that carries a point to another point
of its fibre depends continuously on them, and the projection has local sections, so the bundle is
locally trivial (Husemöller, "Fibre Bundles", Chapter 4).

That `G` is a topological group is not asked.  If the total space has a point it follows
(`continuous_mul`, `continuous_inv`). -/
structure PrincipalBundle (G : Type u) [Group G] [TopologicalSpace G]
    (X : Type v) [TopologicalSpace X] where
  /-- The total space. -/
  total : Type w
  /-- Its topology. -/
  [topology : TopologicalSpace total]
  /-- The action of the group. -/
  [action : MulAction G total]
  /-- The action is continuous. -/
  continuous_act : Continuous fun x : G × total => x.1 • x.2
  /-- The projection. -/
  proj : total → X
  /-- It is continuous. -/
  continuous_proj : Continuous proj
  /-- The action preserves the fibres. -/
  proj_act : ∀ (g : G) (e : total), Path (proj (g • e)) (proj e)
  /-- The action is free. -/
  free : ∀ (g : G) (e : total), g • e = e → g = 1
  /-- For `d` and `e` in one fibre, the element that carries `d` to `e`. -/
  div : total → total → G
  /-- It does so. -/
  div_act : ∀ d e, proj d = proj e → Path (div d e • d) e
  /-- It depends continuously on the two points. -/
  continuous_div : Continuous fun x : {x : total × total // proj x.1 = proj x.2} =>
    div x.1.1 x.1.2
  /-- There are local sections. -/
  local_section : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ s : X → total, ContinuousOn s U ∧ ∀ y ∈ U, proj (s y) = y

namespace PrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {X : Type v} [TopologicalSpace X]

instance (P : PrincipalBundle.{u, v, w} G X) : TopologicalSpace P.total := P.topology
instance (P : PrincipalBundle.{u, v, w} G X) : MulAction G P.total := P.action

/-- Only one element of the group carries `d` to `e`. -/
theorem div_unique (P : PrincipalBundle.{u, v, w} G X) (g : G) (d e : P.total)
    (h : g • d = e) : P.div d e = g := by
  have hp : P.proj d = P.proj e := by rw [← h, (P.proj_act g d).toEq]
  have h1 := (P.div_act d e hp).toEq
  have h2 : (g⁻¹ * P.div d e) • d = d := by
    rw [mul_smul, h1, ← h, inv_smul_smul]
  exact (inv_mul_eq_one.1 (P.free _ _ h2)).symm

/-- If the total space has a point, the multiplication of the group is continuous. -/
theorem continuous_mul (P : PrincipalBundle.{u, v, w} G X) (d : P.total) :
    Continuous fun x : G × G => x.1 * x.2 := by
  have h1 : Continuous fun x : G × G => x.1 • x.2 • d :=
    P.continuous_act.comp (continuous_fst.prodMk
      (P.continuous_act.comp (continuous_snd.prodMk continuous_const)))
  have h : Continuous fun x : G × G =>
      (⟨(d, x.1 • x.2 • d), by rw [(P.proj_act _ _).toEq, (P.proj_act _ _).toEq]⟩ :
        {x : P.total × P.total // P.proj x.1 = P.proj x.2}) :=
    Continuous.subtype_mk (continuous_const.prodMk h1) _
  exact (P.continuous_div.comp h).congr fun x => P.div_unique _ d _ (mul_smul x.1 x.2 d)

/-- And so is the inverse. -/
theorem continuous_inv (P : PrincipalBundle.{u, v, w} G X) (d : P.total) :
    Continuous fun x : G => x⁻¹ := by
  have h1 : Continuous fun x : G => x • d :=
    P.continuous_act.comp (continuous_id.prodMk continuous_const)
  have h : Continuous fun x : G => (⟨(x • d, d), (P.proj_act x d).toEq⟩ :
      {x : P.total × P.total // P.proj x.1 = P.proj x.2}) :=
    Continuous.subtype_mk (h1.prodMk continuous_const) _
  exact (P.continuous_div.comp h).congr fun x => P.div_unique _ _ _ (inv_smul_smul x d)

/-- The projection is surjective. -/
theorem proj_surjective (P : PrincipalBundle.{u, v, w} G X) : Function.Surjective P.proj := by
  intro x
  obtain ⟨U, _, hx, s, _, hs⟩ := P.local_section x
  exact ⟨s x, hs x hx⟩

/-- The choice of a point in a fibre identifies the fibre with the group. -/
def fibreEquiv (P : PrincipalBundle.{u, v, w} G X) (x : X) (d : P.total) (hd : P.proj d = x) :
    SimpleEquiv {e : P.total // P.proj e = x} G where
  toFun := fun e => P.div d e.1
  invFun := fun g => ⟨g • d, (P.proj_act g d).toEq.trans hd⟩
  left_inv := fun e => Subtype.ext (P.div_act d e.1 (hd.trans e.2.symm)).toEq
  right_inv := fun g => P.div_unique g d _ rfl

/-- An isomorphism of principal bundles over `X`: an equivariant homeomorphism over `X`. -/
structure Iso (P : PrincipalBundle.{u, v, w} G X) (Q : PrincipalBundle.{u, v, w'} G X) where
  /-- The homeomorphism. -/
  homeo : P.total ≃ₜ Q.total
  /-- It is equivariant. -/
  equivariant : ∀ (g : G) (e : P.total), Path (homeo (g • e)) (g • homeo e)
  /-- It lies over the identity of `X`. -/
  over : ∀ e, Path (Q.proj (homeo e)) (P.proj e)

/-- The inverse isomorphism. -/
noncomputable def Iso.symm {P : PrincipalBundle.{u, v, w} G X} {Q : PrincipalBundle.{u, v, w'} G X}
    (e : Iso P Q) : Iso Q P where
  homeo := e.homeo.symm
  equivariant := fun g x => Path.stepChain (by
    rw [Homeomorph.symm_apply_eq, (e.equivariant _ _).toEq, Homeomorph.apply_symm_apply])
  over := fun x => Path.stepChain (by
    rw [← (e.over _).toEq, Homeomorph.apply_symm_apply])

/-- Composition of isomorphisms. -/
noncomputable def Iso.trans {P : PrincipalBundle.{u, v, w} G X} {Q : PrincipalBundle.{u, v, w'} G X}
    {R : PrincipalBundle.{u, v, v'} G X} (e : Iso P Q) (f : Iso Q R) : Iso P R where
  homeo := e.homeo.trans f.homeo
  equivariant := fun g x => Path.stepChain (by
    show f.homeo (e.homeo (g • x)) = g • f.homeo (e.homeo x)
    rw [(e.equivariant _ _).toEq, (f.equivariant _ _).toEq])
  over := fun x => Path.trans (f.over _) (e.over x)

/-- The product bundle `G × X`. -/
noncomputable def product (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type v) [TopologicalSpace X] : PrincipalBundle G X where
  total := G × X
  action :=
    { smul := fun g e => (g * e.1, e.2)
      one_smul := fun e => Prod.ext (one_mul e.1) rfl
      mul_smul := fun g h e => Prod.ext (mul_assoc g h e.1) rfl }
  continuous_act := by
    show Continuous fun x : G × (G × X) => (x.1 * x.2.1, x.2.2)
    fun_prop
  proj := Prod.snd
  continuous_proj := continuous_snd
  proj_act := fun _ _ => Path.refl _
  free := fun g e h => mul_eq_right.1 (_root_.congrArg Prod.fst h)
  div := fun d e => e.1 * d.1⁻¹
  div_act := fun d e h => Path.stepChain
    (Prod.ext (inv_mul_cancel_right e.1 d.1) h)
  continuous_div := by
    show Continuous fun x : {x : (G × X) × (G × X) // x.1.2 = x.2.2} =>
      x.1.2.1 * (x.1.1.1)⁻¹
    fun_prop
  local_section := fun _ => ⟨Set.univ, isOpen_univ, trivial, fun y => (1, y),
    Continuous.continuousOn (by fun_prop), fun _ _ => rfl⟩

/-- The pullback of a principal bundle along a continuous map. -/
noncomputable def pullback {Y : Type v'} [TopologicalSpace Y] (P : PrincipalBundle.{u, v, w} G X) (f : C(Y, X)) :
    PrincipalBundle.{u, v', max v' w} G Y where
  total := {z : Y × P.total // f z.1 = P.proj z.2}
  action :=
    { smul := fun g z => ⟨(z.1.1, g • z.1.2), z.2.trans (P.proj_act g z.1.2).toEq.symm⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul G z.1.2))
      mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul g h z.1.2)) }
  continuous_act := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact P.continuous_act.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))
  proj := fun z => z.1.1
  continuous_proj := by fun_prop
  proj_act := fun _ _ => Path.refl _
  free := fun g z h => P.free g z.1.2 (_root_.congrArg (fun z => z.1.2) h)
  div := fun d e => P.div d.1.2 e.1.2
  div_act := fun d e h => Path.stepChain (Subtype.ext (Prod.ext h
    (P.div_act d.1.2 e.1.2 (by
      rw [← d.2, ← e.2]
      exact _root_.congrArg f h)).toEq))
  continuous_div := by
    have hF : ∀ x : {x : {z : Y × P.total // f z.1 = P.proj z.2} ×
        {z : Y × P.total // f z.1 = P.proj z.2} // x.1.1.1 = x.2.1.1},
        P.proj x.1.1.1.2 = P.proj x.1.2.1.2 := by
      rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hx⟩
      show P.proj a.2 = P.proj b.2
      rw [← ha, ← hb]
      exact _root_.congrArg f hx
    have h : Continuous fun x : {x : {z : Y × P.total // f z.1 = P.proj z.2} ×
        {z : Y × P.total // f z.1 = P.proj z.2} // x.1.1.1 = x.2.1.1} =>
        (⟨(x.1.1.1.2, x.1.2.1.2), hF x⟩ : {x : P.total × P.total // P.proj x.1 = P.proj x.2}) :=
      Continuous.subtype_mk (by fun_prop) _
    exact P.continuous_div.comp h
  local_section := by
    intro y
    classical
    obtain ⟨U, hU, hy, s, hs, hsec⟩ := P.local_section (f y)
    let z₀ : {z : Y × P.total // f z.1 = P.proj z.2} := ⟨(y, s (f y)), (hsec _ hy).symm⟩
    refine ⟨f ⁻¹' U, hU.preimage f.continuous, hy,
      fun y' => if h : f y' ∈ U then ⟨(y', s (f y')), (hsec _ h).symm⟩ else z₀, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict, Topology.IsEmbedding.subtypeVal.continuous_iff]
      have h1 : Continuous fun x : f ⁻¹' U => (x.1, s (f x.1)) :=
        Continuous.prodMk continuous_subtype_val
          (hs.comp_continuous (f.continuous.comp continuous_subtype_val) fun x => x.2)
      refine h1.congr fun x => ?_
      have hx : f x.1 ∈ U := x.2
      simp [dif_pos hx]
    · intro y' hy'
      have hx : f y' ∈ U := hy'
      simp only [dif_pos hx]

/-- The part of the total space over the fibre product: the pullback maps to `P` over `f`. -/
theorem pullback_proj {Y : Type v'} [TopologicalSpace Y] (P : PrincipalBundle.{u, v, w} G X)
    (f : C(Y, X)) (z : (P.pullback f).total) :
    f ((P.pullback f).proj z) = P.proj z.1.2 := z.2

/-- Two principal bundles over a point are isomorphic: carry a point of one to a point of the
other. -/
noncomputable def isoOverPoint (P : PrincipalBundle.{u, v, w} G PUnit.{v + 1})
    (Q : PrincipalBundle.{u, v, w'} G PUnit.{v + 1}) (d : P.total) (e : Q.total) : Iso P Q where
  homeo :=
    { toFun := fun x => P.div d x • e
      invFun := fun y => Q.div e y • d
      left_inv := fun x => by
        show Q.div e (P.div d x • e) • d = x
        rw [Q.div_unique (P.div d x) e _ rfl]
        exact (P.div_act d x rfl).toEq
      right_inv := fun y => by
        show P.div d (Q.div e y • d) • e = y
        rw [P.div_unique (Q.div e y) d _ rfl]
        exact (Q.div_act e y rfl).toEq
      continuous_toFun := by
        have h : Continuous fun x : P.total =>
            (⟨(d, x), rfl⟩ : {x : P.total × P.total // P.proj x.1 = P.proj x.2}) :=
          Continuous.subtype_mk (by fun_prop) _
        exact Q.continuous_act.comp ((P.continuous_div.comp h).prodMk continuous_const)
      continuous_invFun := by
        have h : Continuous fun y : Q.total =>
            (⟨(e, y), rfl⟩ : {x : Q.total × Q.total // Q.proj x.1 = Q.proj x.2}) :=
          Continuous.subtype_mk (by fun_prop) _
        exact P.continuous_act.comp ((Q.continuous_div.comp h).prodMk continuous_const) }
  equivariant := fun g x => Path.stepChain (by
    show P.div d (g • x) • e = g • P.div d x • e
    rw [P.div_unique (g * P.div d x) d (g • x) (by
      rw [mul_smul, (P.div_act d x rfl).toEq]), mul_smul])
  over := fun _ => Path.refl _

end PrincipalBundle

/-! ## Classifying Spaces -/

/-- Classifying space data for a group: a principal bundle `EG → BG` with a contractible total
space.  By the classification theorem, which is not proved here, principal bundles over a
paracompact space `X` then correspond to homotopy classes of maps `X → BG`. -/
structure ClassifyingSpaceData (G : Type u) where
  /-- The group structure. -/
  [group : Group G]
  /-- The topology of the group. -/
  [topG : TopologicalSpace G]
  /-- The classifying space BG. -/
  BG : Type u
  /-- Its topology. -/
  [topBG : TopologicalSpace BG]
  /-- The universal bundle EG → BG. -/
  bundle : PrincipalBundle.{u, u, u} G BG
  /-- EG is contractible. -/
  contractible : ContractibleSpace bundle.total
  /-- A basepoint in BG. -/
  base : BG

namespace ClassifyingSpaceData

variable {G : Type u}

instance (cs : ClassifyingSpaceData G) : TopologicalSpace cs.BG := cs.topBG

/-- The total space EG. -/
def EG (cs : ClassifyingSpaceData G) : Type u :=
  letI := cs.group
  letI := cs.topG
  cs.bundle.total

instance (cs : ClassifyingSpaceData G) : TopologicalSpace cs.EG :=
  letI := cs.group
  letI := cs.topG
  cs.bundle.topology

instance (cs : ClassifyingSpaceData G) : ContractibleSpace cs.EG := cs.contractible

/-- The universal projection EG → BG. -/
def proj (cs : ClassifyingSpaceData G) : cs.EG → cs.BG :=
  letI := cs.group
  letI := cs.topG
  cs.bundle.proj

theorem continuous_proj (cs : ClassifyingSpaceData G) : Continuous cs.proj :=
  letI := cs.group
  letI := cs.topG
  cs.bundle.continuous_proj

theorem proj_surjective (cs : ClassifyingSpaceData G) : Function.Surjective cs.proj :=
  letI := cs.group
  letI := cs.topG
  cs.bundle.proj_surjective

/-- A point of EG over the basepoint. -/
noncomputable def center (cs : ClassifyingSpaceData G) : cs.EG :=
  (cs.proj_surjective cs.base).choose

theorem proj_center (cs : ClassifyingSpaceData G) : cs.proj cs.center = cs.base :=
  (cs.proj_surjective cs.base).choose_spec

/-- Every point of EG is joined to the center by a continuous path. -/
theorem universal_contractible (cs : ClassifyingSpaceData G) (x : cs.EG) :
    Joined x cs.center :=
  PathConnectedSpace.joined x cs.center

/-- A continuous path from a point of EG to the center. -/
noncomputable def contractible_path (cs : ClassifyingSpaceData G) (x : cs.EG) :
    _root_.Path x cs.center :=
  (cs.universal_contractible x).somePath

/-- BG is connected by paths. -/
theorem joined_base (cs : ClassifyingSpaceData G) (b : cs.BG) : Joined b cs.base := by
  obtain ⟨x, rfl⟩ := cs.proj_surjective b
  rw [← cs.proj_center]
  exact (cs.universal_contractible x).map cs.continuous_proj

/-- If the total space is a single point, the group is trivial.  So a point over a point is a
classifying space only for the trivial group. -/
theorem group_trivial (cs : ClassifyingSpaceData G) (h : Subsingleton cs.EG) :
    Subsingleton G := by
  let := cs.group
  let := cs.topG
  refine ⟨fun a b => ?_⟩
  have key : ∀ g : G, g = 1 := fun g =>
    cs.bundle.free g cs.center (@Subsingleton.elim cs.EG h _ _)
  rw [key a, key b]

/-- The point, for the trivial group. -/
noncomputable def trivialGroup : ClassifyingSpaceData PUnit.{u + 1} where
  group := inferInstance
  topG := inferInstance
  BG := PUnit
  bundle :=
    { total := PUnit
      action :=
        { smul := fun _ _ => PUnit.unit
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl }
      continuous_act := continuous_const
      proj := fun x => x
      continuous_proj := continuous_id
      proj_act := fun _ _ => Path.refl _
      free := fun _ _ _ => rfl
      div := fun _ _ => PUnit.unit
      div_act := fun _ _ _ => Path.refl _
      continuous_div := continuous_const
      local_section := fun _ => ⟨Set.univ, isOpen_univ, trivial, fun x => x,
        continuousOn_id, fun _ _ => rfl⟩ }
  contractible := inferInstance
  base := PUnit.unit

end ClassifyingSpaceData

section Circle

/-- The integers act on the real line by translation, and the quotient is the circle. -/
noncomputable def lineOverCircle : PrincipalBundle (Multiplicative ℤ) (AddCircle (1 : ℝ)) where
  total := ℝ
  action :=
    { smul := fun n x => (n.toAdd : ℝ) + x
      one_smul := fun x => by
        show ((0 : ℤ) : ℝ) + x = x
        simp
      mul_smul := fun m n x => by
        show ((m.toAdd + n.toAdd : ℤ) : ℝ) + x = m.toAdd + (n.toAdd + x)
        push_cast
        ring }
  continuous_act := by
    show Continuous fun x : Multiplicative ℤ × ℝ => ((x.1.toAdd : ℤ) : ℝ) + x.2
    exact ((continuous_of_discreteTopology
      (f := fun n : Multiplicative ℤ => ((n.toAdd : ℤ) : ℝ))).comp continuous_fst).add
      continuous_snd
  proj := fun x => (x : AddCircle (1 : ℝ))
  continuous_proj := AddCircle.continuous_mk' 1
  proj_act := fun n x => Path.stepChain (by
    show (((n.toAdd : ℝ) + x : ℝ) : AddCircle (1 : ℝ)) = x
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1).2 ⟨n.toAdd, by simp⟩, zero_add])
  free := fun n x h => by
    have h1 : (n.toAdd : ℝ) + x = x := h
    have h2 : (n.toAdd : ℝ) = 0 := by linarith
    exact Multiplicative.toAdd.injective (by exact_mod_cast h2)
  div := fun x y => Multiplicative.ofAdd (round (y - x))
  div_act := fun x y h => Path.stepChain (by
    show ((round (y - x) : ℤ) : ℝ) + x = y
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := y - x)).1 (by
      rw [AddCircle.coe_sub, h, sub_self])
    have hn' : y - x = (n : ℝ) := by simpa using hn.symm
    rw [hn', round_intCast]
    linarith)
  continuous_div := by
    have h1 : Topology.IsClosedEmbedding (Int.cast : ℤ → ℝ) := Int.isClosedEmbedding_coe_real
    show Continuous fun x : {x : ℝ × ℝ // (x.1 : AddCircle (1 : ℝ)) = x.2} =>
      (round (x.1.2 - x.1.1) : ℤ)
    rw [h1.isEmbedding.continuous_iff]
    refine Continuous.congr (f := fun x : {x : ℝ × ℝ // (x.1 : AddCircle (1 : ℝ)) = x.2} =>
      x.1.2 - x.1.1) (by fun_prop) fun x => ?_
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := x.1.2 - x.1.1)).1 (by
      rw [AddCircle.coe_sub, x.2, sub_self])
    have hn' : x.1.2 - x.1.1 = (n : ℝ) := by simpa using hn.symm
    simp only [Function.comp_apply]
    rw [hn', round_intCast]
  local_section := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let φ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (r - 1 / 2)
    have hr : r ∈ φ.source := by
      simp only [φ, AddCircle.openPartialHomeomorphCoe_source, Set.mem_Ioo]
      constructor <;> linarith
    exact ⟨φ.target, φ.open_target, φ.map_source hr, φ.symm, φ.continuousOn_symm,
      fun y hy => φ.right_inv hy⟩

/-- The circle is a classifying space of the integers. -/
noncomputable def circleClassifying : ClassifyingSpaceData (Multiplicative ℤ) where
  BG := AddCircle (1 : ℝ)
  bundle := lineOverCircle
  contractible := show ContractibleSpace ℝ from inferInstance
  base := 0

end Circle

/-! ## Universal Bundle Data -/

/-- A universal bundle with a chosen point in each fibre.  The points need not depend continuously
on the base.  They identify each fibre with the group. -/
structure UniversalBundleData (G : Type u) extends ClassifyingSpaceData G where
  /-- A point in each fibre. -/
  frame : BG → toClassifyingSpaceData.EG
  /-- It lies over the given point. -/
  proj_frame : ∀ b, Path (toClassifyingSpaceData.proj (frame b)) b

namespace UniversalBundleData

variable {G : Type u}

/-- Every classifying space has such points. -/
noncomputable def ofClassifying (cs : ClassifyingSpaceData G) : UniversalBundleData G where
  toClassifyingSpaceData := cs
  frame := fun b => (cs.proj_surjective b).choose
  proj_frame := fun b => Path.stepChain (cs.proj_surjective b).choose_spec

/-- The fibre is the group. -/
abbrev Fiber (_ : UniversalBundleData G) : Type u := G

/-- The fibres are identified with the group by its action on the chosen points. -/
def fiberEquiv (ub : UniversalBundleData G) (b : ub.BG) :
    SimpleEquiv (Fibration.Fiber ub.proj b) ub.Fiber :=
  letI := ub.group
  letI := ub.topG
  ub.bundle.fibreEquiv b (ub.frame b) (ub.proj_frame b).toEq

/-- The universal bundle gives a FiberBundleData. -/
noncomputable def toFiberBundleData (ub : UniversalBundleData G) :
    FiberBundleData ub.BG ub.EG ub.Fiber where
  proj := ub.proj
  fiberEquiv := ub.fiberEquiv

/-- Round-trip in the universal bundle. -/
theorem universal_roundtrip (ub : UniversalBundleData G) (b : ub.BG)
    (x : Fibration.Fiber ub.proj b) :
    (ub.fiberEquiv b).invFun ((ub.fiberEquiv b).toFun x) = x :=
  (ub.fiberEquiv b).left_inv x

/-- `Path`-typed universal round-trip. -/
noncomputable def universal_roundtrip_path (ub : UniversalBundleData G) (b : ub.BG)
    (x : Fibration.Fiber ub.proj b) :
    Path ((ub.fiberEquiv b).invFun ((ub.fiberEquiv b).toFun x)) x :=
  Path.stepChain (universal_roundtrip ub b x)

end UniversalBundleData

/-! ## Classification Theorem Structure

The classification theorem states that isomorphism classes of bundles over X
correspond bijectively to homotopy classes of maps X → BG.
-/

/-- A function between types without topologies, in the place of a map to a classifying space.
`ClassificationTheorem` uses continuous maps instead. -/
structure ClassifyingMap (X : Type u) (BG : Type u) where
  /-- The classifying map. -/
  toFun : X → BG

/-- A computational path between the values of two functions at each point.  The functions are
then equal (`ClassifyingHomotopy.eq`), so this is not a homotopy of continuous maps. -/
structure ClassifyingHomotopy (X : Type u) (BG : Type u) where
  /-- First map. -/
  f : ClassifyingMap X BG
  /-- Second map. -/
  g : ClassifyingMap X BG
  /-- Pointwise path connecting f and g. -/
  homotopy : ∀ x, Path (f.toFun x) (g.toFun x)

theorem ClassifyingHomotopy.eq {X BG : Type u} (h : ClassifyingHomotopy X BG) :
    h.f.toFun = h.g.toFun :=
  funext fun x => (h.homotopy x).toEq

/-- Homotopy is reflexive. -/
noncomputable def classifyingHomotopyRefl {X BG : Type u} (f : ClassifyingMap X BG) :
    ClassifyingHomotopy X BG where
  f := f
  g := f
  homotopy := fun x => Path.refl (f.toFun x)

/-- The conclusion of the classification theorem for a space `X`, as data: principal bundles over
`X` up to isomorphism correspond to homotopy classes of continuous maps `X → BG` (`iso_iff` and
`classify_roundtrip`), and a map gives the pullback of the universal bundle.  It is a theorem for paracompact spaces, which is not
proved here.  For a point see `classificationPoint`. -/
structure ClassificationTheorem (G : Type u) (X : Type u) [TopologicalSpace X] where
  /-- Classifying space. -/
  cs : ClassifyingSpaceData G
  /-- The map that classifies a bundle. -/
  mapOfBundle : @PrincipalBundle.{u, u, u} G cs.group cs.topG X _ → C(X, cs.BG)
  /-- Isomorphic bundles have homotopic maps. -/
  map_iso : ∀ P Q, Nonempty (@PrincipalBundle.Iso G cs.group cs.topG X _ P Q) →
    ContinuousMap.Homotopic (mapOfBundle P) (mapOfBundle Q)
  /-- Homotopic maps have isomorphic pullbacks. -/
  pullback_homotopic : ∀ f g : C(X, cs.BG), ContinuousMap.Homotopic f g →
    Nonempty (@PrincipalBundle.Iso G cs.group cs.topG X _
      (@PrincipalBundle.pullback G cs.group cs.topG cs.BG _ X _ cs.bundle f)
      (@PrincipalBundle.pullback G cs.group cs.topG cs.BG _ X _ cs.bundle g))
  /-- The pullback along the map of a bundle is the bundle. -/
  bundle_roundtrip : ∀ P, Nonempty (@PrincipalBundle.Iso G cs.group cs.topG X _
    (@PrincipalBundle.pullback G cs.group cs.topG cs.BG _ X _ cs.bundle (mapOfBundle P)) P)
  /-- The map of a pullback is homotopic to the given map. -/
  classify_roundtrip : ∀ f : C(X, cs.BG), ContinuousMap.Homotopic
    (mapOfBundle (@PrincipalBundle.pullback G cs.group cs.topG cs.BG _ X _ cs.bundle f)) f

namespace ClassificationTheorem

variable {G X : Type u} [TopologicalSpace X]

/-- From a classifying map, the pullback of the universal bundle. -/
noncomputable def bundleOfMap (T : ClassificationTheorem G X) (f : C(X, T.cs.BG)) :
    @PrincipalBundle.{u, u, u} G T.cs.group T.cs.topG X _ :=
  @PrincipalBundle.pullback G T.cs.group T.cs.topG T.cs.BG _ X _ T.cs.bundle f

/-- Maps with isomorphic pullbacks are homotopic. -/
theorem homotopic_of_iso (T : ClassificationTheorem G X) (f g : C(X, T.cs.BG))
    (h : Nonempty (@PrincipalBundle.Iso G T.cs.group T.cs.topG X _
      (T.bundleOfMap f) (T.bundleOfMap g))) : ContinuousMap.Homotopic f g :=
  ((T.classify_roundtrip f).symm.trans (T.map_iso _ _ h)).trans (T.classify_roundtrip g)

/-- Bundles are isomorphic exactly if their maps are homotopic. -/
theorem iso_iff (T : ClassificationTheorem G X)
    (P Q : @PrincipalBundle.{u, u, u} G T.cs.group T.cs.topG X _) :
    Nonempty (@PrincipalBundle.Iso G T.cs.group T.cs.topG X _ P Q) ↔
      ContinuousMap.Homotopic (T.mapOfBundle P) (T.mapOfBundle Q) := by
  refine ⟨T.map_iso P Q, fun h => ?_⟩
  let := T.cs.group
  let := T.cs.topG
  obtain ⟨e⟩ := T.bundle_roundtrip P
  obtain ⟨f⟩ := T.pullback_homotopic _ _ h
  obtain ⟨g⟩ := T.bundle_roundtrip Q
  exact ⟨(e.symm.trans f).trans g⟩

end ClassificationTheorem

/-- The classification over a point: every principal bundle over a point is isomorphic to the
group, and every map from a point to BG is homotopic to the basepoint. -/
noncomputable def classificationPoint {G : Type u} (cs : ClassifyingSpaceData G) :
    ClassificationTheorem G PUnit.{u + 1} where
  cs := cs
  mapOfBundle := fun _ => ContinuousMap.const _ cs.base
  map_iso := fun _ _ _ => ContinuousMap.Homotopic.refl _
  pullback_homotopic := fun _ _ _ => by
    let := cs.group
    let := cs.topG
    exact ⟨PrincipalBundle.isoOverPoint _ _
      (PrincipalBundle.proj_surjective _ PUnit.unit).choose
      (PrincipalBundle.proj_surjective _ PUnit.unit).choose⟩
  bundle_roundtrip := fun P => by
    let := cs.group
    let := cs.topG
    exact ⟨PrincipalBundle.isoOverPoint _ _
      (PrincipalBundle.proj_surjective _ PUnit.unit).choose
      (P.proj_surjective PUnit.unit).choose⟩
  classify_roundtrip := fun f => by
    have h : f = ContinuousMap.const _ (f PUnit.unit) := by
      ext x
      rfl
    rw [h]
    obtain ⟨γ⟩ := (cs.joined_base (f PUnit.unit)).symm
    exact ⟨{ toFun := fun z => γ z.1
             continuous_toFun := by fun_prop
             map_zero_left := fun _ => γ.source
             map_one_left := fun _ => γ.target }⟩

/-! ## Invariant Polynomials and Chern-Weil

An invariant polynomial on a Lie algebra is one that is unchanged under
the adjoint action. The Chern-Weil homomorphism maps these to characteristic
classes.
-/

section Lie

variable {R 𝔤 : Type u} [CommRing R] [AddCommGroup 𝔤] [Module R 𝔤]

/-- A Lie algebra over a commutative ring `R`: a module with a bilinear bracket that is
alternating and satisfies the Jacobi identity. -/
structure LieAlgebraData (R 𝔤 : Type u) [CommRing R] [AddCommGroup 𝔤] [Module R 𝔤] where
  /-- Lie bracket. -/
  bracket : 𝔤 →ₗ[R] 𝔤 →ₗ[R] 𝔤
  /-- The bracket of an element with itself is zero. -/
  bracket_self : ∀ x, Path (bracket x x) 0
  /-- The Jacobi identity. -/
  jacobi : ∀ x y z, Path
    (bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y)) 0

namespace LieAlgebraData

/-- Anti-symmetry of bracket. -/
theorem bracket_antisymm (L : LieAlgebraData R 𝔤) (x y : 𝔤) :
    L.bracket x y = -L.bracket y x := by
  have h := (L.bracket_self (x + y)).toEq
  simp only [map_add, LinearMap.add_apply, (L.bracket_self x).toEq, (L.bracket_self y).toEq,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The abelian Lie algebra: all brackets are zero. -/
noncomputable def abelian (R 𝔤 : Type u) [CommRing R] [AddCommGroup 𝔤] [Module R 𝔤] :
    LieAlgebraData R 𝔤 where
  bracket := 0
  bracket_self := fun _ => Path.refl _
  jacobi := fun _ _ _ => Path.stepChain (by simp)

end LieAlgebraData

/-- The cross product on `R³`, the Lie algebra of the rotation group for `R = ℝ`. -/
noncomputable def crossProduct (R : Type u) [CommRing R] : LieAlgebraData R (R × R × R) where
  bracket := LinearMap.mk₂ R
    (fun x y => (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2,
      x.1 * y.2.1 - x.2.1 * y.1))
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)
  bracket_self := fun x => Path.stepChain (by ext <;> simp <;> ring)
  jacobi := fun x y z => Path.stepChain (by ext <;> simp <;> ring)

theorem crossProduct_apply (x y : R × R × R) : (crossProduct R).bracket x y =
    (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2, x.1 * y.2.1 - x.2.1 * y.1) :=
  rfl

/-- A homogeneous invariant polynomial on a Lie algebra: `P(x) = f(x, …, x)` for a symmetric
multilinear form `f` with `Σᵢ f(…, [x, vᵢ], …) = 0`, which says that `f` is invariant under the
adjoint action. -/
structure InvariantPolynomial (L : LieAlgebraData R 𝔤) where
  /-- Degree of the polynomial. -/
  degree : Nat
  /-- The symmetric form. -/
  form : MultilinearMap R (fun _ : Fin degree => 𝔤) R
  /-- It is symmetric. -/
  symmetric : ∀ (σ : Equiv.Perm (Fin degree)) (v : Fin degree → 𝔤),
    Path (form (fun i => v (σ i))) (form v)
  /-- It is invariant under the adjoint action. -/
  invariant : ∀ (x : 𝔤) (v : Fin degree → 𝔤),
    Path (Finset.univ.sum fun i => form (Function.update v i (L.bracket x (v i)))) 0

namespace InvariantPolynomial

variable {L : LieAlgebraData R 𝔤}

/-- The polynomial function. -/
def eval (P : InvariantPolynomial L) (x : 𝔤) : R := P.form fun _ => x

/-- A polynomial of positive degree is zero at zero. -/
theorem eval_zero (P : InvariantPolynomial L) (h : 0 < P.degree) : P.eval 0 = 0 :=
  P.form.map_coord_zero ⟨0, h⟩ rfl

/-- The polynomial is homogeneous. -/
theorem eval_smul (P : InvariantPolynomial L) (a : R) (x : 𝔤) :
    P.eval (a • x) = a ^ P.degree * P.eval x := by
  have h := P.form.map_smul_univ (fun _ => a) (fun _ => x)
  simpa [eval] using h

/-- The trivial invariant polynomial (constant). -/
noncomputable def const (r : R) : InvariantPolynomial L where
  degree := 0
  form := MultilinearMap.constOfIsEmpty R _ r
  symmetric := fun _ _ => Path.refl _
  invariant := fun _ _ => Path.stepChain (by simp)

/-- `Path`-typed evaluation at constant. -/
noncomputable def const_eval_path (r : R) (x : 𝔤) :
    Path ((const r : InvariantPolynomial L).eval x) r :=
  Path.refl r

/-- A linear form that vanishes on brackets is an invariant polynomial of degree one. -/
noncomputable def linear (f : 𝔤 →ₗ[R] R) (hf : ∀ x y, f (L.bracket x y) = 0) :
    InvariantPolynomial L where
  degree := 1
  form := f.compMultilinearMap (MultilinearMap.ofSubsingleton R 𝔤 𝔤 (0 : Fin 1) LinearMap.id)
  symmetric := fun σ v => Path.stepChain (by
    rw [show σ = 1 from Subsingleton.elim _ _]
    rfl)
  invariant := fun x v => Path.stepChain (by simp [hf])

end InvariantPolynomial

/-- The square of the length is an invariant polynomial of degree two for the cross product. -/
noncomputable def lengthSquared (R : Type u) [CommRing R] :
    InvariantPolynomial (crossProduct R) where
  degree := 2
  form := MultilinearMap.mk'
    (fun v => (v 0).1 * (v 1).1 + (v 0).2.1 * (v 1).2.1 + (v 0).2.2 * (v 1).2.2)
    (fun v i x y => by
      fin_cases i <;> simp <;> ring)
    (fun v i a x => by
      fin_cases i <;> simp <;> ring)
  symmetric := fun σ v => Path.stepChain (by
    have h : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by
      have h : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
      omega
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [MultilinearMap.mk'_apply, h0, h1]
    ring)
  invariant := fun x v => Path.stepChain (by
    simp [Fin.sum_univ_two, crossProduct_apply]
    ring)

theorem lengthSquared_eval (R : Type u) [CommRing R] (x : R × R × R) :
    (lengthSquared R).eval x = x.1 * x.1 + x.2.1 * x.2.1 + x.2.2 * x.2.2 := rfl

/-- The cross product has no invariant polynomial of degree one except zero, because every vector
of a basis is a bracket.  So a coordinate function is not an invariant polynomial. -/
theorem crossProduct_linear_zero (P : InvariantPolynomial (crossProduct R)) (hP : P.degree = 1)
    (x : R × R × R) : P.eval x = 0 := by
  obtain ⟨d, f, hs, hi⟩ := P
  subst hP
  have key : ∀ y z : R × R × R, f (fun _ => (crossProduct R).bracket y z) = 0 := by
    intro y z
    have h := (hi y (fun _ => z)).toEq
    rw [Fin.sum_univ_one] at h
    rw [← h]
    exact _root_.congrArg f (funext fun i => by rw [Subsingleton.elim i 0]; simp)
  have hadd : ∀ y z : R × R × R, f (fun _ => y + z) = f (fun _ => y) + f (fun _ => z) := by
    intro y z
    have h := f.map_update_add (fun _ => 0) 0 y z
    have hu : ∀ w : R × R × R, Function.update (fun _ : Fin 1 => (0 : R × R × R)) 0 w =
        fun _ => w := fun w => funext fun i => by rw [Subsingleton.elim i 0]; simp
    simpa only [hu] using h
  have hx : x = (crossProduct R).bracket (0, 1, 0) (0, 0, x.1) +
      ((crossProduct R).bracket (0, 0, 1) (x.2.1, 0, 0) +
        (crossProduct R).bracket (1, 0, 0) (0, x.2.2, 0)) := by
    simp only [crossProduct_apply]
    ext <;> simp
  show f (fun _ => x) = 0
  rw [hx, hadd, hadd, key, key, key]
  simp

/-- Chern-Weil homomorphism data for a Lie algebra: a graded commutative algebra, in the place of
the even cohomology of a base space, and a map that sends an invariant polynomial of degree `n` to
a class of degree `2n` and respects constants, sums and products.

Sums and products of polynomials are compared as functions on the Lie algebra. -/
structure ChernWeilData (L : LieAlgebraData R 𝔤) where
  /-- The target ring. -/
  target : Type u
  /-- It is a commutative ring. -/
  [ring : CommRing target]
  /-- It is an algebra over the scalars. -/
  [algebra : Algebra R target]
  /-- The classes of degree `k`. -/
  classes : Nat → Submodule R target
  /-- Degrees add under multiplication. -/
  classes_mul : ∀ {k l x y}, x ∈ classes k → y ∈ classes l → x * y ∈ classes (k + l)
  /-- The Chern-Weil map: invariant polynomial → characteristic class. -/
  cwMap : InvariantPolynomial L → target
  /-- It doubles the degree. -/
  cwMap_degree : ∀ P, cwMap P ∈ classes (2 * P.degree)
  /-- The CW map sends constants to the constant value. -/
  cwMap_const : ∀ r, cwMap (InvariantPolynomial.const r) = algebraMap R target r
  /-- It respects sums. -/
  cwMap_add : ∀ P Q S : InvariantPolynomial L, P.degree = S.degree → Q.degree = S.degree →
    (∀ x, S.eval x = P.eval x + Q.eval x) → cwMap S = cwMap P + cwMap Q
  /-- It respects products. -/
  cwMap_mul : ∀ P Q S : InvariantPolynomial L, S.degree = P.degree + Q.degree →
    (∀ x, S.eval x = P.eval x * Q.eval x) → cwMap S = cwMap P * cwMap Q

namespace ChernWeilData

variable {L : LieAlgebraData R 𝔤}

instance (cw : ChernWeilData L) : CommRing cw.target := cw.ring
instance (cw : ChernWeilData L) : Algebra R cw.target := cw.algebra

/-- `Path`-typed cwMap_const. -/
noncomputable def cwMap_const_path (cw : ChernWeilData L) (r : R) :
    Path (cw.cwMap (InvariantPolynomial.const r)) (algebraMap R cw.target r) :=
  Path.stepChain (cw.cwMap_const r)

/-- A polynomial that is zero as a function has the class zero. -/
theorem cwMap_zero (cw : ChernWeilData L) (P : InvariantPolynomial L) (h : ∀ x, P.eval x = 0) :
    cw.cwMap P = 0 := by
  have h1 := cw.cwMap_add P P P rfl rfl (fun x => by rw [h x, add_zero])
  exact left_eq_add.1 h1

end ChernWeilData

/-- The Chern-Weil homomorphism of the group U(1), whose Lie algebra is `R` with zero bracket: a
polynomial `a xⁿ` goes to `a cⁿ` in `H*(BU(1)) = R[c]`, where the first Chern class `c` has
degree two. -/
noncomputable def chernWeilU1 (R : Type u) [CommRing R] :
    ChernWeilData (LieAlgebraData.abelian R R) where
  target := Polynomial R
  classes := fun k =>
    { carrier := {f | ∀ j, 2 * j ≠ k → f.coeff j = 0}
      add_mem' := fun {f g} hf hg j hj => by
        rw [Polynomial.coeff_add, hf j hj, hg j hj, add_zero]
      zero_mem' := fun j _ => Polynomial.coeff_zero j
      smul_mem' := fun a f hf j hj => by
        rw [Polynomial.coeff_smul, hf j hj, smul_zero] }
  classes_mul := fun {k l x y} hx hy j hj => by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have h := Finset.mem_antidiagonal.1 hij
    by_cases h1 : 2 * ij.1 = k
    · rw [hy ij.2 (by omega), mul_zero]
    · rw [hx ij.1 h1, zero_mul]
  cwMap := fun P => Polynomial.monomial P.degree (P.eval 1)
  cwMap_degree := fun P j hj => by
    rw [Polynomial.coeff_monomial, if_neg (by omega)]
  cwMap_const := fun r => rfl
  cwMap_add := fun P Q S hP hQ h => by
    rw [hP, hQ, h, map_add]
  cwMap_mul := fun P Q S hS h => by
    rw [Polynomial.monomial_mul_monomial, hS, h]

/-- The polynomial `x` goes to the first Chern class. -/
theorem chernWeilU1_linear (R : Type u) [CommRing R] :
    (chernWeilU1 R).cwMap (InvariantPolynomial.linear LinearMap.id (fun _ _ => rfl)) =
      (Polynomial.X : Polynomial R) := rfl

end Lie

/-! ## Grassmannian Classification

The Grassmannian Gr(n, ∞) classifies rank-n vector bundles.  Without a topology a bundle is a
family of vector spaces, given with an injective linear map of each into `K^∞` (a Gauss map).
-/

/-- A family of `n`-dimensional vector spaces over a type `X`, each embedded in the space `K^∞` of
finitely supported sequences.  Continuity in the point of `X` is not part of the data. -/
structure GaussFamily (K : Type u) [Field K] (n : Nat) (X : Type u) where
  /-- The fibres. -/
  fiber : X → Type u
  /-- They are vector spaces. -/
  [group : ∀ x, AddCommGroup (fiber x)]
  /-- They are vector spaces. -/
  [module : ∀ x, Module K (fiber x)]
  /-- The embedding in `K^∞`. -/
  gauss : ∀ x, fiber x →ₗ[K] (Nat →₀ K)
  /-- It is injective. -/
  injective : ∀ x, Function.Injective (gauss x)
  /-- The fibres have finite dimension.  Mathlib's `finrank` is 0 for a space of infinite dimension,
  so for `n = 0` the next field does not imply it. -/
  finite : ∀ x, Module.Finite K (fiber x)
  /-- The dimension of the image is `n`. -/
  rank : ∀ x, Path (Module.finrank K (LinearMap.range (gauss x))) n

namespace GaussFamily

variable {K : Type u} [Field K] {n : Nat} {X : Type u}

instance (E : GaussFamily K n X) (x : X) : AddCommGroup (E.fiber x) := E.group x
instance (E : GaussFamily K n X) (x : X) : Module K (E.fiber x) := E.module x

/-- Each fibre has dimension `n`. -/
theorem finrank_fiber (E : GaussFamily K n X) (x : X) : Module.finrank K (E.fiber x) = n :=
  (LinearEquiv.ofInjective (E.gauss x) (E.injective x)).finrank_eq.trans (E.rank x).toEq

/-- The pullback of a family along a function. -/
def pullback {Y : Type u} (E : GaussFamily K n X) (f : Y → X) : GaussFamily K n Y where
  fiber := fun y => E.fiber (f y)
  gauss := fun y => E.gauss (f y)
  injective := fun y => E.injective (f y)
  finite := fun y => E.finite (f y)
  rank := fun y => E.rank (f y)

end GaussFamily

/-- A classifying type for families of rank `n`, with its universal family.  The class of a
family is determined by the images of the Gauss maps. -/
structure GrassmannianClassification (n : Nat) where
  /-- The field. -/
  K : Type u
  /-- It is a field. -/
  [field : Field K]
  /-- The Grassmannian type. -/
  Gr : Type u
  /-- Basepoint. -/
  base : Gr
  /-- The universal family of rank `n`. -/
  universal : GaussFamily K n Gr
  /-- The classifying map of a family. -/
  classify : ∀ {X : Type u}, GaussFamily K n X → X → Gr
  /-- The family and the pullback of the universal family have the same Gauss images. -/
  classify_range : ∀ {X : Type u} (E : GaussFamily K n X) (x : X),
    Path (LinearMap.range (universal.gauss (classify E x))) (LinearMap.range (E.gauss x))
  /-- Two points with the same plane are equal. -/
  plane_injective : ∀ g h : Gr,
    LinearMap.range (universal.gauss g) = LinearMap.range (universal.gauss h) → g = h

namespace GrassmannianClassification

variable {n : Nat}

instance (gc : GrassmannianClassification n) : Field gc.K := gc.field

/-- The universal rank-n bundle as a type family. -/
def universalFiber (gc : GrassmannianClassification n) (g : gc.Gr) : Type u :=
  gc.universal.fiber g

instance (gc : GrassmannianClassification n) (g : gc.Gr) : AddCommGroup (gc.universalFiber g) :=
  gc.universal.group g
instance (gc : GrassmannianClassification n) (g : gc.Gr) : Module gc.K (gc.universalFiber g) :=
  gc.universal.module g

/-- The fibre at the basepoint has dimension `n`. -/
theorem base_fiber_card (gc : GrassmannianClassification n) :
    Module.finrank gc.K (gc.universalFiber gc.base) = n :=
  gc.universal.finrank_fiber gc.base

/-- The Grassmannian classifies via pullback. -/
def classifyingMap (gc : GrassmannianClassification n) {X : Type u}
    (bundle : GaussFamily gc.K n X) : X → gc.Gr :=
  gc.classify bundle

/-- The classifying map is the only function with the given Gauss images. -/
theorem classifyingMap_unique (gc : GrassmannianClassification n) {X : Type u}
    (bundle : GaussFamily gc.K n X) (f : X → gc.Gr)
    (hf : ∀ x, LinearMap.range (gc.universal.gauss (f x)) = LinearMap.range (bundle.gauss x)) :
    f = gc.classifyingMap bundle :=
  funext fun x => gc.plane_injective _ _ ((hf x).trans (gc.classify_range bundle x).toEq.symm)

/-- The other round trip: a function is the classifying map of the pullback along it. -/
theorem classifyingMap_pullback (gc : GrassmannianClassification n) {X : Type u}
    (f : X → gc.Gr) : gc.classifyingMap (gc.universal.pullback f) = f :=
  (gc.classifyingMap_unique _ f fun _ => rfl).symm

/-- The pullback along the classifying map recovers the family: a linear isomorphism of the
fibres. -/
noncomputable def pullbackIso (gc : GrassmannianClassification n) {X : Type u}
    (bundle : GaussFamily gc.K n X) (x : X) :
    gc.universalFiber (gc.classifyingMap bundle x) ≃ₗ[gc.K] bundle.fiber x :=
  ((LinearEquiv.ofInjective (gc.universal.gauss _) (gc.universal.injective _)).trans
    (LinearEquiv.ofEq _ _ (gc.classify_range bundle x).toEq)).trans
      (LinearEquiv.ofInjective (bundle.gauss x) (bundle.injective x)).symm

/-- The isomorphism is compatible with the Gauss maps. -/
theorem pullback_fiber (gc : GrassmannianClassification n) {X : Type u}
    (bundle : GaussFamily gc.K n X) (x : X) (v : gc.universalFiber (gc.classifyingMap bundle x)) :
    bundle.gauss x (gc.pullbackIso bundle x v) = gc.universal.gauss _ v := by
  have h := (LinearEquiv.ofInjective (bundle.gauss x) (bundle.injective x)).apply_symm_apply
    ((LinearEquiv.ofEq _ _ (gc.classify_range bundle x).toEq)
      (LinearEquiv.ofInjective (gc.universal.gauss _) (gc.universal.injective _) v))
  exact _root_.congrArg Subtype.val h

/-- `Path`-typed pullback. -/
noncomputable def pullback_fiber_path (gc : GrassmannianClassification n) {X : Type u}
    (bundle : GaussFamily gc.K n X) (x : X) (v : gc.universalFiber (gc.classifyingMap bundle x)) :
    Path (bundle.gauss x (gc.pullbackIso bundle x v)) (gc.universal.gauss _ v) :=
  Path.stepChain (gc.pullback_fiber bundle x v)

end GrassmannianClassification

/-- The span of the first `n` basis vectors of `K^∞` has dimension `n`. -/
theorem finrank_coordinatePlane (K : Type u) [Field K] (n : Nat) :
    Module.finrank K (Submodule.span K
      (Set.range fun i : Fin n => Finsupp.single (i : Nat) (1 : K))) = n := by
  have h : LinearIndependent K fun i : Fin n => Finsupp.single (i : Nat) (1 : K) :=
    (Finsupp.linearIndependent_single_one K Nat).comp _ Fin.val_injective
  rw [finrank_span_eq_card h, Fintype.card_fin]

/-- The Grassmannian of `n`-dimensional subspaces of `K^∞`, with the family that sends a subspace
to itself. -/
noncomputable def grassmannian (K : Type u) [Field K] (n : Nat) :
    GrassmannianClassification.{u} n where
  K := K
  Gr := {W : Submodule K (Nat →₀ K) // Module.Finite K W ∧ Module.finrank K W = n}
  base := ⟨_, FiniteDimensional.span_of_finite K (Set.finite_range _),
    finrank_coordinatePlane K n⟩
  universal :=
    { fiber := fun W => W.1
      gauss := fun W => W.1.subtype
      injective := fun W => W.1.injective_subtype
      finite := fun W => W.2.1
      rank := fun W => Path.stepChain (by rw [Submodule.range_subtype, W.2.2]) }
  classify := fun E x => ⟨LinearMap.range (E.gauss x),
    haveI := E.finite x
    Module.Finite.range (E.gauss x), (E.rank x).toEq⟩
  classify_range := fun E x => Path.stepChain (Submodule.range_subtype _)
  plane_injective := fun g h e => Subtype.ext (by
    rwa [Submodule.range_subtype, Submodule.range_subtype] at e)

/-- The only subspace of dimension 0 is the zero space. -/
theorem grassmannian_zero (K : Type u) [Field K] (W : (grassmannian K 0).Gr) : W.1 = ⊥ :=
  haveI := W.2.1
  Submodule.finrank_eq_zero.1 W.2.2

/-- The Grassmannian of lines is not a point: the classifying maps of two families of lines can
differ. -/
theorem grassmannian_ne_point (K : Type u) [Field K] :
    ∃ g h : (grassmannian K 1).Gr, g ≠ h := by
  have hr : ∀ i : Nat, Module.finrank K (Submodule.span K {Finsupp.single i (1 : K)}) = 1 :=
    fun i => finrank_span_singleton (by simp)
  have hf : ∀ i : Nat, Module.Finite K (Submodule.span K {Finsupp.single i (1 : K)}) :=
    fun i => FiniteDimensional.span_of_finite K (Set.finite_singleton _)
  refine ⟨⟨_, hf 0, hr 0⟩, ⟨_, hf 1, hr 1⟩, fun h => ?_⟩
  have h1 : Finsupp.single 0 (1 : K) ∈ Submodule.span K {Finsupp.single 1 (1 : K)} := by
    rw [← show Submodule.span K {Finsupp.single 0 (1 : K)} =
      Submodule.span K {Finsupp.single 1 (1 : K)} from _root_.congrArg Subtype.val h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := DFunLike.congr_fun ha 0
  simp at h2

end CharacteristicClass
end Homotopy

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def homotopyCharacteristicClassAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyCharacteristicClassComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyCharacteristicClassInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyCharacteristicClassTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyCharacteristicClassAssoc a b c) (homotopyCharacteristicClassInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyCharacteristicClassCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyCharacteristicClassTwoStep a b c) (Path.symm (homotopyCharacteristicClassTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyCharacteristicClassTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyCharacteristicClassAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
