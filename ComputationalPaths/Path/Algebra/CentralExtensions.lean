/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Central Extensions

This module formalizes central extensions using computational paths:
Path-valued cocycles, the extension of a cocycle, stem extensions, and
extensions of cyclic groups.

## Key Constructions

| Definition/Theorem              | Description                                     |
|---------------------------------|-------------------------------------------------|
| `CentralExtension`             | Central extension with exactness                 |
| `TwoCocycle`                    | 2-cocycle with Path-valued cocycle condition     |
| `TwoCocycle.extension`          | The central extension of a cocycle               |
| `section_iff`                   | It splits exactly if the cocycle is a coboundary |
| `comm_of_split`                 | A split extension of a commutative group is commutative |
| `comm_of_cyclic`                | A central extension of a cyclic group is commutative |
| `stem_of_cyclic`                | So cyclic groups have no stem extension          |
| `heisenbergStem`                | The Heisenberg group is a stem extension         |
| `lift_unique`                   | Lifts from a perfect group are unique            |

## References

- Schur, "Über die Darstellung der endlichen Gruppen"
- Karpilovsky, "The Schur Multiplier"
- Brown, "Cohomology of Groups"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace CentralExtensions

universe u v w

open scoped commutatorElement

/-! ## Central Extensions -/

/-- A central extension of `G` by `A`. -/
structure CentralExtension (A : Type u) (E : Type v) (G : Type w) [CommGroup A] [Group E]
    [Group G] where
  /-- The inclusion of the kernel. -/
  injection : A →* E
  /-- The projection. -/
  projection : E →* G
  /-- The inclusion is injective. -/
  injective : Function.Injective injection
  /-- The projection is surjective. -/
  surjective : Function.Surjective projection
  /-- Exactness: the kernel of the projection is the image of the inclusion. -/
  exact_at_E : ∀ x, projection x = 1 ↔ ∃ a, injection a = x
  /-- The kernel is central. -/
  central : ∀ (a : A) (x : E), Path (injection a * x) (x * injection a)

/-! ## 2-Cocycles -/

/-- A 2-cocycle, written multiplicatively. -/
structure TwoCocycle (G : Type u) (A : Type v) [Group G] [CommGroup A] where
  /-- The values. -/
  toFun : G → G → A
  /-- It is normalised on the left. -/
  normalized_left : ∀ g, Path (toFun 1 g) 1
  /-- It is normalised on the right. -/
  normalized_right : ∀ g, Path (toFun g 1) 1
  /-- The cocycle condition. -/
  cocycle_cond : ∀ g h k, Path (toFun g h * toFun (g * h) k) (toFun g (h * k) * toFun h k)

section Cocycle

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- The set of the extension of a cocycle. -/
@[ext] structure TwoCocycle.Ext (f : TwoCocycle G A) where
  /-- The component in the kernel. -/
  fst : A
  /-- The component in the quotient. -/
  snd : G

namespace TwoCocycle

variable (f : TwoCocycle G A)

instance : Mul f.Ext := ⟨fun x y => ⟨x.fst * y.fst * f.toFun x.snd y.snd, x.snd * y.snd⟩⟩

instance : One f.Ext := ⟨⟨1, 1⟩⟩

instance : Inv f.Ext := ⟨fun x => ⟨(x.fst * f.toFun x.snd⁻¹ x.snd)⁻¹, x.snd⁻¹⟩⟩

@[simp] theorem mul_fst (x y : f.Ext) :
    (x * y).fst = x.fst * y.fst * f.toFun x.snd y.snd := rfl

@[simp] theorem mul_snd (x y : f.Ext) : (x * y).snd = x.snd * y.snd := rfl

@[simp] theorem one_fst : (1 : f.Ext).fst = 1 := rfl

@[simp] theorem one_snd : (1 : f.Ext).snd = 1 := rfl

/-- The cocycle condition is associativity. -/
instance : Group f.Ext :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · show x.fst * y.fst * f.toFun x.snd y.snd * z.fst * f.toFun (x.snd * y.snd) z.snd =
          x.fst * (y.fst * z.fst * f.toFun y.snd z.snd) * f.toFun x.snd (y.snd * z.snd)
        have h := (f.cocycle_cond x.snd y.snd z.snd).toEq
        calc x.fst * y.fst * f.toFun x.snd y.snd * z.fst * f.toFun (x.snd * y.snd) z.snd
            = x.fst * y.fst * z.fst *
                (f.toFun x.snd y.snd * f.toFun (x.snd * y.snd) z.snd) := by
              ac_rfl
          _ = x.fst * y.fst * z.fst *
                (f.toFun x.snd (y.snd * z.snd) * f.toFun y.snd z.snd) := by rw [h]
          _ = _ := by ac_rfl
      · exact mul_assoc _ _ _)
    (fun x => by
      ext
      · show 1 * x.fst * f.toFun 1 x.snd = x.fst
        rw [(f.normalized_left x.snd).toEq, one_mul, mul_one]
      · exact one_mul _)
    (fun x => by
      ext
      · show (x.fst * f.toFun x.snd⁻¹ x.snd)⁻¹ * x.fst * f.toFun x.snd⁻¹ x.snd = 1
        rw [mul_assoc, inv_mul_cancel]
      · exact inv_mul_cancel _)

/-- The central extension of a cocycle. -/
noncomputable def extension : CentralExtension A f.Ext G where
  injection :=
    { toFun := fun a => ⟨a, 1⟩
      map_one' := rfl
      map_mul' := fun a b => by
        ext
        · show a * b = a * b * f.toFun 1 1
          rw [(f.normalized_left 1).toEq, mul_one]
        · exact (one_mul 1).symm }
  projection :=
    { toFun := fun x => x.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  injective := fun _ _ h => _root_.congrArg Ext.fst h
  surjective := fun g => ⟨⟨1, g⟩, rfl⟩
  exact_at_E := fun x => ⟨fun h => ⟨x.fst, Ext.ext rfl (show (1 : G) = x.snd from h.symm)⟩,
    by rintro ⟨a, rfl⟩; rfl⟩
  central := fun a x => Path.stepChain (by
    ext
    · show a * x.fst * f.toFun 1 x.snd = x.fst * a * f.toFun x.snd 1
      rw [(f.normalized_left _).toEq, (f.normalized_right _).toEq, mul_comm a]
    · show 1 * x.snd = x.snd * 1
      rw [one_mul, mul_one])

/-- A cochain whose coboundary is the cocycle. -/
structure Trivialization where
  /-- The cochain. -/
  cochain : G → A
  /-- Its coboundary. -/
  coboundary : ∀ g h, Path (cochain g * cochain h * f.toFun g h) (cochain (g * h))

/-- The extension has a homomorphic section exactly if the cocycle is a coboundary. -/
theorem section_iff :
    (∃ s : G →* f.Ext, ∀ g, f.extension.projection (s g) = g) ↔ Nonempty f.Trivialization := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨⟨fun g => (s g).fst, fun g h => Path.stepChain ?_⟩⟩
    have h1 : ∀ g, (s g).snd = g := hs
    rw [map_mul, mul_fst, h1, h1]
  · rintro ⟨t⟩
    exact ⟨MonoidHom.mk' (fun g => ⟨t.cochain g, g⟩) (fun g h => by
      ext
      · exact (t.coboundary g h).toEq.symm
      · rfl), fun _ => rfl⟩

end TwoCocycle

end Cocycle

/-! ## Commutative extensions -/

section Commutative

variable {A : Type u} {E : Type v} {G : Type w} [CommGroup A] [Group E] [Group G]

/-- Two elements over the same element of the quotient differ by an element of the kernel. -/
theorem CentralExtension.exists_kernel (X : CentralExtension A E G) {x y : E}
    (h : X.projection x = X.projection y) : ∃ a, x = X.injection a * y := by
  obtain ⟨a, ha⟩ := (X.exact_at_E (x * y⁻¹)).1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

/-- Kernel elements can be moved out of a commutator. -/
theorem CentralExtension.comm_of_comm (X : CentralExtension A E G) {x y : E} (a b : A)
    (h : x * y = y * x) :
    X.injection a * x * (X.injection b * y) = X.injection b * y * (X.injection a * x) := by
  have h1 := (X.central b x).toEq
  have h2 := (X.central a y).toEq
  calc X.injection a * x * (X.injection b * y)
      = X.injection a * (x * X.injection b) * y := by group
    _ = X.injection a * X.injection b * (x * y) := by rw [← h1]; group
    _ = X.injection b * X.injection a * (y * x) := by
        rw [h, ← map_mul, mul_comm a b, map_mul]
    _ = X.injection b * (X.injection a * y) * x := by group
    _ = _ := by rw [h2]; group

/-- A split central extension of a commutative group is commutative. -/
theorem comm_of_split (X : CentralExtension A E G) (hG : ∀ g h : G, g * h = h * g)
    (s : G →* E) (hs : ∀ g, X.projection (s g) = g) (x y : E) : x * y = y * x := by
  obtain ⟨a, ha⟩ := X.exists_kernel (x := x) (y := s (X.projection x)) (hs _).symm
  obtain ⟨b, hb⟩ := X.exists_kernel (x := y) (y := s (X.projection y)) (hs _).symm
  rw [ha, hb]
  exact X.comm_of_comm a b (by rw [← map_mul, hG, map_mul])

/-- A central extension of a cyclic group is commutative. -/
theorem comm_of_cyclic (X : CentralExtension A E G) (g : G)
    (hg : ∀ h : G, ∃ n : Int, g ^ n = h) (x y : E) : x * y = y * x := by
  obtain ⟨z, hz⟩ := X.surjective g
  obtain ⟨m, hm⟩ := hg (X.projection x)
  obtain ⟨n, hn⟩ := hg (X.projection y)
  obtain ⟨a, ha⟩ := X.exists_kernel (x := x) (y := z ^ m) (by rw [map_zpow, hz, hm])
  obtain ⟨b, hb⟩ := X.exists_kernel (x := y) (y := z ^ n) (by rw [map_zpow, hz, hn])
  rw [ha, hb]
  exact X.comm_of_comm a b (by rw [← zpow_add, ← zpow_add, add_comm])

/-! ## Stem Extensions -/

/-- A stem extension: the kernel lies in the commutator subgroup. -/
structure StemExtension (A : Type u) (E : Type v) (G : Type w) [CommGroup A] [Group E]
    [Group G] extends CentralExtension A E G where
  /-- The kernel consists of products of commutators. -/
  stem_property : ∀ a : A, injection a ∈ commutator E

/-- A stem extension of a cyclic group has a trivial kernel, so the Schur multiplier of a
cyclic group is trivial. -/
theorem stem_of_cyclic (X : StemExtension A E G) (g : G)
    (hg : ∀ h : G, ∃ n : Int, g ^ n = h) (a : A) : a = 1 := by
  have h1 : commutator E ≤ ⊥ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_def,
      comm_of_cyclic X.toCentralExtension g hg x y]
    group
  apply X.injective
  rw [map_one]
  exact Subgroup.mem_bot.1 (h1 (X.stem_property a))

end Commutative

/-! ## The Heisenberg group -/

/-- The cocycle `(x, y), (x', y') ↦ x y'` of the additive group of pairs. -/
noncomputable def heisenberg (R : Type u) [Ring R] :
    TwoCocycle (Multiplicative (R × R)) (Multiplicative R) where
  toFun := fun g h => Multiplicative.ofAdd (g.toAdd.1 * h.toAdd.2)
  normalized_left := fun g => Path.stepChain (_root_.congrArg Multiplicative.ofAdd (zero_mul _))
  normalized_right := fun g => Path.stepChain (_root_.congrArg Multiplicative.ofAdd (mul_zero _))
  cocycle_cond := fun g h k => Path.stepChain (_root_.congrArg Multiplicative.ofAdd (by
    show g.toAdd.1 * h.toAdd.2 + (g.toAdd.1 + h.toAdd.1) * k.toAdd.2 =
      g.toAdd.1 * (h.toAdd.2 + k.toAdd.2) + h.toAdd.1 * k.toAdd.2
    rw [add_mul, mul_add, add_assoc]))

/-- In the Heisenberg group an element of the kernel is a commutator. -/
theorem heisenberg_commutator {R : Type u} [Ring R] (r : R) :
    let x : (heisenberg R).Ext := ⟨1, Multiplicative.ofAdd (r, 0)⟩
    let y : (heisenberg R).Ext := ⟨1, Multiplicative.ofAdd (0, 1)⟩
    (heisenberg R).extension.injection (Multiplicative.ofAdd r) * (y * x) = x * y := by
  refine TwoCocycle.Ext.ext ?_ ?_
  · show r + (0 + 0 + 0 * 0) + 0 * (1 + 0) = 0 + 0 + r * (1 : R)
    simp
  · show (0 : R × R) + ((0, 1) + (r, 0)) = (r, 0) + (0, 1)
    simp

/-- The Heisenberg group is a stem extension. -/
noncomputable def heisenbergStem (R : Type u) [Ring R] :
    StemExtension (Multiplicative R) (heisenberg R).Ext (Multiplicative (R × R)) where
  toCentralExtension := (heisenberg R).extension
  stem_property := fun a => by
    let x : (heisenberg R).Ext := ⟨1, Multiplicative.ofAdd (a.toAdd, 0)⟩
    let y : (heisenberg R).Ext := ⟨1, Multiplicative.ofAdd (0, 1)⟩
    have h : (heisenberg R).extension.injection a * (y * x) = x * y :=
      heisenberg_commutator a.toAdd
    have h1 : (heisenberg R).extension.injection a = ⁅x, y⁆ := by
      rw [commutatorElement_def, ← h]
      group
    rw [h1, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-- It has no homomorphic section, so its cocycle is not a coboundary. -/
theorem heisenberg_not_split : IsEmpty (heisenberg Int).Trivialization := by
  constructor
  intro t
  obtain ⟨s, hs⟩ := (heisenberg Int).section_iff.2 ⟨t⟩
  have h1 := comm_of_split (heisenberg Int).extension (fun g h => mul_comm g h) s hs
    ⟨1, Multiplicative.ofAdd (1, 0)⟩ ⟨1, Multiplicative.ofAdd (0, 1)⟩
  have h2 : (0 : Int) + 0 + 1 * 1 = 0 + 0 + 0 * 0 := _root_.congrArg TwoCocycle.Ext.fst h1
  exact absurd h2 (by decide)

/-! ## Lifts from perfect groups -/

/-- Two homomorphisms from a perfect group to a central extension that agree in the quotient
are equal.  This is the uniqueness in the universal property of a universal central
extension. -/
theorem lift_unique {A : Type u} {E : Type v} {G : Type w} {U : Type w} [CommGroup A] [Group E]
    [Group G] [Group U] (X : CentralExtension A E G) (hU : commutator U = ⊤) (φ ψ : U →* E)
    (h : ∀ u, X.projection (φ u) = X.projection (ψ u)) : φ = ψ := by
  have h1 : commutator U ≤ φ.eqLocus ψ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨a, ha⟩ := X.exists_kernel (h x)
    obtain ⟨b, hb⟩ := X.exists_kernel (h y)
    show φ ⁅x, y⁆ = ψ ⁅x, y⁆
    have e1 := (X.central b (ψ x)).toEq
    have e3 : X.injection a * X.injection b = X.injection b * X.injection a := by
      rw [← map_mul, mul_comm, map_mul]
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_def,
      commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ha, hb]
    calc X.injection a * ψ x * (X.injection b * ψ y)
        = X.injection a * (ψ x * X.injection b) * ψ y := by group
      _ = X.injection a * X.injection b * (ψ x * ψ y) := by rw [← e1]; group
      _ = X.injection b * X.injection a * (ψ x * ψ y) := by rw [e3]
      _ = X.injection b * X.injection a *
            (ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ * ψ y * ψ x) := by group
      _ = ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ * (X.injection b * ψ y) * (X.injection a * ψ x) := by
          have k1 := (X.central a (ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ * ψ y)).toEq
          have k2 := (X.central b (ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹)).toEq
          calc X.injection b * X.injection a * (ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ * ψ y * ψ x)
              = X.injection b * (X.injection a * (ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ * ψ y)) * ψ x := by
                group
            _ = (X.injection b * (ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹)) * ψ y *
                  (X.injection a * ψ x) := by rw [k1]; group
            _ = _ := by rw [k2]; group
  rw [hU] at h1
  exact MonoidHom.ext (fun u => h1 (Subgroup.mem_top u))

end CentralExtensions
end Algebra
end Path
end ComputationalPaths
