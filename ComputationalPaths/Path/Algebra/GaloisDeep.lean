/-
# Galois Theory via Computational Paths

The part of Galois theory that holds for every group action: the correspondence
between sets of fixed points and stabilizers, the orbit-stabilizer theorem, and
the maps between transitive G-sets, which are the maps between connected
coverings. The last section has the conjugation of the Gaussian integers.

## Main results
- `galois_connection`: fixed points and stabilizers are a Galois connection
- `fixed_closed`: sets of fixed points are determined by their stabilizers
- `orbit_stabilizer`: the orbit-stabilizer theorem
- `GMap.unique`, `gmap_exists_iff`: maps from a transitive G-set
- `endo_iff`: endomorphisms of a transitive G-set
- `deck_iff`: deck transformations, the bijective endomorphisms
- `gaussian_fixed`: the Gaussian integers fixed by conjugation are the integers

The fundamental theorem for field extensions is `IsGalois.intermediateFieldEquivSubgroup`
in Mathlib.
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Ring.Action.Group
import Mathlib.Algebra.Star.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace GaloisDeep

universe u v w

section Action

variable {G : Type u} {X : Type v} {Y : Type w} [Group G] [MulAction G X] [MulAction G Y]

/-! ## Fixed points and stabilizers -/

/-- The points that are fixed by all elements of a set. -/
def fixedBy (X : Type v) [MulAction G X] (H : Set G) : Set X := { x | ∀ g ∈ H, g • x = x }

/-- The elements that fix all points of a set. -/
def fixing (G : Type u) [Group G] [MulAction G X] (T : Set X) : Set G :=
  { g | ∀ x ∈ T, g • x = x }

/-- Fixed points and stabilizers are a Galois connection. -/
theorem galois_connection (H : Set G) (T : Set X) : T ⊆ fixedBy X H ↔ H ⊆ fixing G T :=
  ⟨fun h g hg x hx => h hx g hg, fun h x hx g hg => h hg x hx⟩

/-- A set of fixed points is determined by the elements that fix it. -/
noncomputable def fixed_closed (H : Set G) :
    Path (fixedBy X (fixing G (fixedBy X H))) (fixedBy X H) :=
  Path.stepChain (Set.Subset.antisymm
    (fun _ hx g hg => hx g (fun _ hy => hy g hg))
    ((galois_connection _ _).2 (fun _ hg => hg)))

/-! ## Orbits -/

/-- The orbit-stabilizer theorem. -/
noncomputable def orbit_stabilizer [Fintype G] (x : X) [Fintype (MulAction.orbit G x)]
    [Fintype (MulAction.stabilizer G x)] :
    Path (Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x))
      (Fintype.card G) :=
  Path.stepChain (MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x)

/-- So a group of 5 elements has no orbit with 2 elements. -/
theorem no_orbit_of_two [Fintype G] (hG : Fintype.card G = 5) (x : X)
    [Fintype (MulAction.orbit G x)] [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) ≠ 2 := by
  intro h
  have h1 := (orbit_stabilizer (G := G) x).toEq
  rw [h, hG] at h1
  omega

/-! ## Maps of G-sets -/

/-- An equivariant map. -/
structure GMap (G : Type u) (X : Type v) (Y : Type w) [Group G] [MulAction G X]
    [MulAction G Y] where
  /-- The function. -/
  toFun : X → Y
  /-- It is equivariant. -/
  equivariant : ∀ (g : G) x, Path (toFun (g • x)) (g • toFun x)

/-- A map from a transitive G-set is determined by its value at one point. -/
theorem GMap.unique (x : X) (hx : ∀ x', ∃ g : G, g • x = x') (φ ψ : GMap G X Y)
    (h : φ.toFun x = ψ.toFun x) (x' : X) : φ.toFun x' = ψ.toFun x' := by
  obtain ⟨g, rfl⟩ := hx x'
  rw [(φ.equivariant g x).toEq, (ψ.equivariant g x).toEq, h]

/-- There is a map that sends `x` to `y` exactly if every element that fixes `x` also
fixes `y`. -/
theorem gmap_exists_iff (x : X) (hx : ∀ x', ∃ g : G, g • x = x') (y : Y) :
    (∃ φ : GMap G X Y, φ.toFun x = y) ↔
      MulAction.stabilizer G x ≤ MulAction.stabilizer G y := by
  constructor
  · rintro ⟨φ, rfl⟩ g hg
    have hg' : g • x = x := hg
    show g • φ.toFun x = φ.toFun x
    rw [← (φ.equivariant g x).toEq, hg']
  · intro h
    have key : ∀ g g' : G, g • x = g' • x → g • y = g' • y := by
      intro g g' e
      have h1 : g'⁻¹ * g ∈ MulAction.stabilizer G x := by
        show (g'⁻¹ * g) • x = x
        rw [mul_smul, e, inv_smul_smul]
      have h2 : (g'⁻¹ * g) • y = y := h h1
      rw [mul_smul, inv_smul_eq_iff] at h2
      exact h2
    refine ⟨⟨fun x' => (hx x').choose • y, fun g x' => Path.stepChain ?_⟩, ?_⟩
    · rw [← mul_smul]
      refine key _ _ ?_
      rw [(hx (g • x')).choose_spec, mul_smul, (hx x').choose_spec]
    · show (hx x).choose • y = y
      rw [key _ 1 ((hx x).choose_spec.trans (one_smul G x).symm), one_smul]

/-- An element fixes `g • x` exactly if its conjugate by `g⁻¹` fixes `x`. -/
theorem fix_smul_iff (x : X) (g h : G) : h • g • x = g • x ↔ (g⁻¹ * h * g) • x = x := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

/-- Some endomorphism of a transitive G-set sends `x` to `g • x` exactly if conjugation by
`g⁻¹` maps the stabilizer of `x` into itself.  For an infinite stabilizer the endomorphism
need not be injective. -/
theorem endo_iff (x : X) (hx : ∀ x', ∃ g : G, g • x = x') (g : G) :
    (∃ φ : GMap G X X, φ.toFun x = g • x) ↔
      ∀ h ∈ MulAction.stabilizer G x, g⁻¹ * h * g ∈ MulAction.stabilizer G x := by
  rw [gmap_exists_iff x hx]
  exact forall_congr' (fun h => forall_congr' (fun _ => fix_smul_iff x g h))

/-- Some deck transformation, that is some bijective endomorphism, of a transitive G-set sends
`x` to `g • x` exactly if conjugation by `g⁻¹` maps the stabilizer of `x` onto itself, so
exactly if `g` is in the normalizer of the stabilizer. -/
theorem deck_iff (x : X) (hx : ∀ x', ∃ g : G, g • x = x') (g : G) :
    (∃ φ : GMap G X X, Function.Bijective φ.toFun ∧ φ.toFun x = g • x) ↔
      ∀ h, h ∈ MulAction.stabilizer G x ↔ g⁻¹ * h * g ∈ MulAction.stabilizer G x := by
  constructor
  · rintro ⟨φ, hφ, e⟩ h
    show h • x = x ↔ (g⁻¹ * h * g) • x = x
    rw [← fix_smul_iff, ← e, ← (φ.equivariant h x).toEq]
    exact hφ.1.eq_iff.symm
  · intro H
    obtain ⟨φ, e⟩ := (endo_iff x hx g).2 (fun h hh => (H h).1 hh)
    refine ⟨φ, ⟨fun x₁ x₂ h12 => ?_, fun y => ?_⟩, e⟩
    · obtain ⟨a, rfl⟩ := hx x₁
      obtain ⟨b, rfl⟩ := hx x₂
      rw [(φ.equivariant a x).toEq, (φ.equivariant b x).toEq, e] at h12
      have h1 : (b⁻¹ * a) • g • x = g • x := by rw [mul_smul, h12, inv_smul_smul]
      have h2 : (b⁻¹ * a) • x = x := (H (b⁻¹ * a)).2 ((fix_smul_iff x g _).1 h1)
      rw [mul_smul, inv_smul_eq_iff] at h2
      exact h2
    · obtain ⟨a, rfl⟩ := hx y
      refine ⟨(a * g⁻¹) • x, ?_⟩
      rw [(φ.equivariant _ x).toEq, e, mul_smul, inv_smul_smul]

end Action

/-! ## The Gaussian integers -/

/-- The Gaussian integers fixed by the conjugation, as an element of the group of ring
automorphisms, are the integers. -/
theorem gaussian_fixed (z : Zsqrtd (-1)) :
    z ∈ fixedBy (Zsqrtd (-1)) ({starRingAut} : Set (RingAut (Zsqrtd (-1)))) ↔
      ∃ n : Int, (n : Zsqrtd (-1)) = z := by
  constructor
  · intro h
    have h1 : -z.im = z.im := _root_.congrArg Zsqrtd.im (h _ rfl)
    exact ⟨z.re, Zsqrtd.ext (by simp) (by rw [Zsqrtd.im_intCast]; omega)⟩
  · rintro ⟨n, rfl⟩ g hg
    rw [Set.mem_singleton_iff.1 hg]
    refine Zsqrtd.ext rfl ?_
    show -(n : Zsqrtd (-1)).im = (n : Zsqrtd (-1)).im
    rw [Zsqrtd.im_intCast, neg_zero]

/-- The imaginary unit is not fixed. -/
theorem unit_not_fixed : (⟨0, 1⟩ : Zsqrtd (-1)) ∉
    fixedBy (Zsqrtd (-1)) ({starRingAut} : Set (RingAut (Zsqrtd (-1)))) := by
  intro h
  have h1 : (-1 : Int) = 1 := _root_.congrArg Zsqrtd.im (h _ rfl)
  omega

end GaloisDeep
end Algebra
end Path
end ComputationalPaths
