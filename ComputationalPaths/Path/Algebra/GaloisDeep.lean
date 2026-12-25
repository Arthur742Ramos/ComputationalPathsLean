/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Ring.Action.Group
import Mathlib.Algebra.Star.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Galois Theory

The part of Galois theory that holds for every group action: the correspondence
between sets of fixed points and stabilizers, the orbit-stabilizer theorem, and
the maps between transitive G-sets, which are the maps between connected
coverings. The last two sections have the conjugation of the Gaussian integers and the
Frobenius automorphism of the field with four elements.

## Main results
- `galois_connection`: fixed points and stabilizers are a Galois connection
- `fixed_closed`: sets of fixed points are determined by their stabilizers
- `fixing_fixedBy_ne`: a set of group elements without the unit isn't determined by its
  fixed points
- `orbit_stabilizer`: the orbit-stabilizer theorem
- `GMap.unique`, `gmap_exists_iff`: maps from a transitive G-set
- `endo_iff`: endomorphisms of a transitive G-set
- `deck_iff`: deck transformations, the bijective endomorphisms
- `gaussian_fixed`: the Gaussian integers fixed by conjugation are the integers
- `F4.eq_one_or_frobenius`, `F4.fixedBy_frobenius`, `F4.fixing_fixedBy_frobenius`: the Galois
  group of the field with four elements, its fixed field, and the group that fixes it
- `F4.fixing_fixedBy_subgroup`, `F4.fixedBy_fixing_subring`: the Galois correspondence of this
  field, with both round trips

The fundamental theorem for field extensions is `IsGalois.intermediateFieldEquivSubgroup`
in Mathlib.
-/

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
  ⟨fun h g hg _x hx => h hx g hg, fun h x hx _g hg => h hg x hx⟩

/-- A set of fixed points is determined by the elements that fix it. -/
noncomputable def fixed_closed (H : Set G) :
    Path (fixedBy X (fixing G (fixedBy X H))) (fixedBy X H) :=
  Path.stepChain (Set.Subset.antisymm
    (fun _ hx g hg => hx g (fun _ hy => hy g hg))
    ((galois_connection _ _).2 (fun _ hg => hg)))

/-- The elements that fix a set of points include the unit, so a set without the unit isn't
determined by its fixed points. -/
theorem fixing_fixedBy_ne {H : Set G} (h : (1 : G) ∉ H) : fixing G (fixedBy X H) ≠ H := by
  intro e
  rw [← e] at h
  exact h fun x _ => one_smul G x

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

/-! ## The field with four elements -/

/-- The field with four elements: `0`, `1`, `ω` and `ω + 1 = ω²`. -/
inductive F4 : Type
  | zero
  | one
  | omega
  | omegaSq
  deriving DecidableEq

namespace F4

/-- Addition: every element is its own negative, and the sum of two of `1`, `ω`, `ω²` is the
third. -/
def add : F4 → F4 → F4
  | zero, y => y
  | x, zero => x
  | one, one => zero
  | one, omega => omegaSq
  | one, omegaSq => omega
  | omega, one => omegaSq
  | omega, omega => zero
  | omega, omegaSq => one
  | omegaSq, one => omega
  | omegaSq, omega => one
  | omegaSq, omegaSq => zero

/-- Multiplication: `1`, `ω`, `ω²` is a cyclic group of order 3. -/
def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, y => y
  | x, one => x
  | omega, omega => omegaSq
  | omega, omegaSq => one
  | omegaSq, omega => one
  | omegaSq, omegaSq => omega

instance : Zero F4 := ⟨zero⟩

instance : One F4 := ⟨one⟩

instance : Add F4 := ⟨add⟩

instance : Mul F4 := ⟨mul⟩

instance : Neg F4 := ⟨fun x => x⟩

instance : CommRing F4 where
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  zero_add := by intro x; cases x <;> rfl
  add_zero := by intro x; cases x <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  neg_add_cancel := by intro x; cases x <;> rfl
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  zero_mul := by intro x; cases x <;> rfl
  mul_zero := by intro x; cases x <;> rfl
  mul_comm := by intro x y; cases x <;> cases y <;> rfl
  left_distrib := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  right_distrib := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The ring is a field: the square of an element that isn't zero is its inverse. -/
theorem mul_sq_eq_one {x : F4} (hx : x ≠ 0) : x * (x * x) = 1 := by
  cases x
  · exact absurd rfl hx
  all_goals rfl

/-- The Frobenius automorphism `x ↦ x²`. It swaps `ω` and `ω²`. -/
def frobenius : RingAut F4 where
  toFun := fun x => x * x
  invFun := fun x => x * x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl
  map_mul' := by intro x y; cases x <;> cases y <;> rfl
  map_add' := by intro x y; cases x <;> cases y <;> rfl

theorem frobenius_ne_one : frobenius ≠ 1 := by
  intro h
  have h1 : omegaSq = omega := RingEquiv.congr_fun h omega
  exact absurd h1 (by decide)

/-- The Galois group has the two elements `1` and `frobenius`. -/
theorem eq_one_or_frobenius (g : RingAut F4) : g = 1 ∨ g = frobenius := by
  have h0 : g zero = zero := map_zero g
  have h1 : g one = one := map_one g
  have hs : g omegaSq = g omega * g omega := map_mul g omega omega
  cases hw : g omega with
  | zero => exact absurd (g.injective (hw.trans h0.symm)) (by decide)
  | one => exact absurd (g.injective (hw.trans h1.symm)) (by decide)
  | omega =>
    rw [hw] at hs
    exact Or.inl (RingEquiv.ext fun x => by cases x <;> assumption)
  | omegaSq =>
    rw [hw] at hs
    exact Or.inr (RingEquiv.ext fun x => by cases x <;> assumption)

/-- The elements fixed by the Frobenius automorphism are those of the prime field. -/
theorem fixedBy_frobenius : fixedBy F4 ({frobenius} : Set (RingAut F4)) = {0, 1} := by
  ext x
  constructor
  · intro h
    have h1 : x * x = x := h frobenius rfl
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · rintro (rfl | rfl) g hg <;> rw [Set.mem_singleton_iff.1 hg] <;> rfl

/-- They are also the elements fixed by the whole Galois group. -/
theorem fixedBy_univ : fixedBy F4 (Set.univ : Set (RingAut F4)) = {0, 1} := by
  rw [← fixedBy_frobenius]
  ext x
  refine ⟨fun h g _ => h g trivial, fun h g _ => ?_⟩
  rcases eq_one_or_frobenius g with rfl | rfl
  · exact one_smul _ x
  · exact h _ rfl

/-- So the round trip from `{frobenius}`, which isn't a subgroup, gives the whole Galois
group. -/
noncomputable def fixing_fixedBy_frobenius :
    Path (fixing (RingAut F4) (fixedBy F4 ({frobenius} : Set (RingAut F4)))) Set.univ :=
  Path.stepChain (Set.eq_univ_of_forall fun g x hx => by
    rw [fixedBy_frobenius, ← fixedBy_univ] at hx
    exact hx g trivial)

/-- It doesn't give `{frobenius}` back. -/
theorem fixing_fixedBy_frobenius_ne :
    fixing (RingAut F4) (fixedBy F4 ({frobenius} : Set (RingAut F4))) ≠ {frobenius} :=
  fixing_fixedBy_ne fun h => frobenius_ne_one (Set.mem_singleton_iff.1 h).symm

/-- The Galois correspondence, first round trip: a subgroup of the Galois group consists of the
automorphisms that fix its fixed points. -/
theorem fixing_fixedBy_subgroup (H : Subgroup (RingAut F4)) :
    fixing (RingAut F4) (fixedBy F4 (H : Set (RingAut F4))) = H := by
  refine Set.Subset.antisymm (fun g hg => ?_) ((galois_connection _ _).1 Set.Subset.rfl)
  by_contra hgH
  have hω : omega ∈ fixedBy F4 (H : Set (RingAut F4)) := by
    intro k hk
    rcases eq_one_or_frobenius k with rfl | rfl
    · rfl
    · rcases eq_one_or_frobenius g with rfl | rfl
      · exact absurd H.one_mem hgH
      · exact absurd hk hgH
  rcases eq_one_or_frobenius g with rfl | rfl
  · exact hgH H.one_mem
  · have h1 : omegaSq = omega := hg omega hω
    exact absurd h1 (by decide)

/-- The Galois correspondence, second round trip: a subring consists of the elements that are
fixed by the automorphisms that fix the subring.  Every subring of a finite field is a field. -/
theorem fixedBy_fixing_subring (K : Subring F4) :
    fixedBy F4 (fixing (RingAut F4) (K : Set F4)) = K := by
  refine Set.Subset.antisymm (fun x hx => ?_) ((galois_connection _ _).2 Set.Subset.rfl)
  by_contra hxK
  have hsq : ∀ y ∈ K, y ≠ 0 → y ≠ 1 → x ∈ K := by
    intro y hy h0 h1
    have h2 : y * y ∈ K := K.mul_mem hy hy
    cases y <;> cases x <;>
      first
      | exact K.zero_mem
      | exact K.one_mem
      | exact hy
      | exact h2
      | exact absurd rfl h0
      | exact absurd rfl h1
  have hf : frobenius ∈ fixing (RingAut F4) (K : Set F4) := by
    intro y hy
    show y * y = y
    by_cases h0 : y = 0
    · rw [h0]; rfl
    by_cases h1 : y = 1
    · rw [h1]; rfl
    exact absurd (hsq y hy h0 h1) hxK
  have h1 : x * x = x := hx frobenius hf
  cases x
  · exact hxK K.zero_mem
  · exact hxK K.one_mem
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

end F4

end GaloisDeep
end Algebra
end Path
end ComputationalPaths
