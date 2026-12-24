/-
# Homomorphisms from presented fundamental groups

A map from the edges of a graph to a group extends to raw paths.  If the relators of a
presentation have equal values, it extends to homotopy classes, and so gives a
homomorphism from the presented fundamental group (von Dyck's theorem).

## Key Results

- `Presented.evalGroup`: the value of a raw path.
- `Presented.evalGroup_homotopy`: homotopic paths have the same value if the relators do.
- `Presented.PiOne.lift`: the homomorphism on `PiOne`.
- `Presented.PiOne.lift_mul_path`, `lift_inv_path`, `lift_conj_path`: the homomorphism laws as
  computational paths in the group.
-/

import ComputationalPaths.Path.Homotopy.PresentedFundamentalGroup

/-!
# Homomorphisms out of presented fundamental groups

For edge values in a group `K` satisfying the relators (`Presented.Respects`),
`Presented.evalGroup` is invariant under `Presented.Homotopy`, so it descends to
`Presented.PiOne.lift`, which preserves products and inverses (`lift_mul`,
`lift_inv`).  Uniqueness of this homomorphism is not proved here.
-/

namespace ComputationalPaths
namespace Path
namespace Presented

universe u v w

variable {G : Graph.{u, v}} {P : Presentation G} {K : Type w} [Group K]

/-- The value of a raw path when the edges have values in a group. -/
def evalGroup (φ : ∀ {x y : G.Point}, G.Edge x y → K) :
    {x y : G.Point} → RawPath G x y → K
  | _, _, .refl _ => 1
  | _, _, .edge e => φ e
  | _, _, .symm p => (evalGroup φ p)⁻¹
  | _, _, .trans p q => evalGroup φ p * evalGroup φ q

/-- The values of the edges satisfy the relators of a presentation. -/
def Respects (P : Presentation G) (φ : ∀ {x y : G.Point}, G.Edge x y → K) : Prop :=
  ∀ {x y : G.Point} {p q : RawPath G x y}, P.Relator p q → evalGroup φ p = evalGroup φ q

/-- Homotopic paths have the same value. -/
theorem evalGroup_homotopy {φ : ∀ {x y : G.Point}, G.Edge x y → K} (hφ : Respects P φ)
    {x y : G.Point} {p q : RawPath G x y} (h : Homotopy P p q) :
    evalGroup φ p = evalGroup φ q := by
  induction h with
  | refl _ => rfl
  | relator h => exact hφ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inv_congr _ ih => simp only [evalGroup, ih]
  | comp_congr _ _ ih₁ ih₂ => simp only [evalGroup, ih₁, ih₂]
  | refl_trans _ => exact one_mul _
  | trans_refl _ => exact mul_one _
  | trans_assoc _ _ _ => exact mul_assoc _ _ _
  | symm_trans _ => exact inv_mul_cancel _
  | trans_symm _ => exact mul_inv_cancel _
  | symm_symm _ => exact inv_inv _
  | symm_refl _ => exact inv_one
  | symm_comp _ _ => exact mul_inv_rev _ _

namespace PiOne

variable {a : G.Point}

/-- Values of the edges that satisfy the relators define a map on the presented
fundamental group. -/
noncomputable def lift (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ) :
    PiOne P a → K :=
  Quot.lift (evalGroup φ) (fun _ _ h => evalGroup_homotopy hφ h)

theorem lift_ofRaw (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ)
    (p : RawPath G a a) : lift φ hφ (ofRaw p : PiOne P a) = evalGroup φ p := rfl

/-- The map is a homomorphism. -/
theorem lift_mul (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ)
    (x y : PiOne P a) : lift φ hφ (mul x y) = lift φ hφ x * lift φ hφ y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => rfl

theorem lift_inv (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ)
    (x : PiOne P a) : lift φ hφ (inv x) = (lift φ hφ x)⁻¹ := by
  induction x using Quot.ind with
  | _ p => rfl

/-- Homotopic raw loops give a path between their values in the group. -/
noncomputable def lift_homotopy_path (φ : ∀ {x y : G.Point}, G.Edge x y → K)
    (hφ : Respects P φ) {p q : RawPath G a a} (h : Homotopy P p q) :
    Path (evalGroup φ p) (evalGroup φ q) :=
  Path.stepChain (evalGroup_homotopy hφ h)

/-- Path-valued certificate that the map preserves products. -/
noncomputable def lift_mul_path (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ)
    (x y : PiOne P a) : Path (lift φ hφ (mul x y)) (lift φ hφ x * lift φ hφ y) :=
  Path.stepChain (lift_mul φ hφ x y)

/-- Path-valued certificate that the map preserves inverses. -/
noncomputable def lift_inv_path (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ)
    (x : PiOne P a) : Path (lift φ hφ (inv x)) (lift φ hφ x)⁻¹ :=
  Path.stepChain (lift_inv φ hφ x)

/-- The map preserves conjugation, by three steps: the law for the outer product, the law for the
inner product, and the law for the inverse. -/
noncomputable def lift_conj_path (φ : ∀ {x y : G.Point}, G.Edge x y → K) (hφ : Respects P φ)
    (x y : PiOne P a) :
    Path (lift φ hφ (mul (mul x y) (inv x))) (lift φ hφ x * lift φ hφ y * (lift φ hφ x)⁻¹) :=
  Path.trans (lift_mul_path φ hφ (mul x y) (inv x))
    (Path.trans (Path.congrArg (· * lift φ hφ (inv x)) (lift_mul_path φ hφ x y))
      (Path.congrArg (lift φ hφ x * lift φ hφ y * ·) (lift_inv_path φ hφ x)))

end PiOne

end Presented
end Path
end ComputationalPaths
