/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.HIT.Pushout
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.Sets
import ComputationalPaths.Path.Rewrite.PathTactic

/-!
# The set-level suspension of the circle

`Circle` is the suspension of `ULift Bool` and `Sphere2` is the suspension of `Circle`,
where a suspension is a pushout, defined as a quotient of `PUnit' ⊕ PUnit'`.

These are sets, not spaces.  A set-level suspension of a type with an element identifies
the two poles, so `Circle` and `Sphere2` have exactly one element each
(`Sphere2.circle_subsingleton`, `Sphere2.subsingletonSphere2`).  They have the
constructors of S¹ and S², but not their homotopy type.  The results on π₁ and π₂ below
follow from this, and say nothing about the topological spheres:

- `sphere2_pi1_trivial`: every element of `π₁(Sphere2)` is the class of `refl`, because
  `Sphere2` has one element.  In fact any two parallel paths in any type are related by
  `RwEq`, so `π₁(A, a)` has one element for every `A`.
- `sphere2_pi2_trivial`: every element of `π₂(Sphere2)` is the identity, because any two
  parallel 2-cells are joined by a 3-cell (`contractibility₃`).  For the topological
  sphere, π₂(S²) is ℤ.

For the topological sphere, π₁(S²) = 1 follows from the Seifert-van Kampen theorem: the
two hemispheres are simply connected and meet in a connected set.  That argument is not
used here.  The lemmas `trivial_left_inclusion` and `trivial_right_inclusion` are the
step in which both inclusions of `π₁(PUnit')` are trivial.

`Circle` is the local abbreviation below, not `CompPath.Circle`.

## References

- HoTT Book, Sections 6.5 (suspensions) and 8.1 (π₁(S¹) = ℤ)
-/

namespace ComputationalPaths
namespace Path

universe u

/-! ## Circle as Suspension of Bool -/

/-- The set-level suspension of `Bool`.  It has one element
(`Sphere2.circle_subsingleton`), so it models S¹ by its constructors only. -/
abbrev Circle : Type u := Suspension (ULift.{u} Bool)

instance nonemptyULiftBool : Nonempty (ULift.{u} Bool) := ⟨⟨true⟩⟩
noncomputable instance nonemptyCircle : Nonempty (Circle : Type u) :=
  ⟨@Suspension.north (ULift.{u} Bool)⟩

/-! ## The 2-Sphere as Suspension of S¹ -/

/-- The set-level suspension of `Circle`, that is `Pushout PUnit' PUnit' Circle`.  It has
    one element (`Sphere2.subsingletonSphere2`), so it models S² by its constructors
    only. -/
abbrev Sphere2 : Type u := Suspension Circle

namespace Sphere2

/-- North pole of S². -/
noncomputable def north : Sphere2 := Suspension.north

/-- South pole of S². -/
noncomputable def south : Sphere2 := Suspension.south

/-- Meridian from north to south, parameterized by a point on S¹. -/
noncomputable def merid (x : Circle) : Path (north : Sphere2) south :=
  Suspension.merid x

/-- The basepoint of S² (we choose the north pole). -/
noncomputable def basepoint : Sphere2 := north

noncomputable instance : Nonempty Sphere2 := ⟨basepoint⟩

/-- `Circle` has at most one element: the meridians identify its two poles. -/
theorem circle_subsingleton : Subsingleton (Circle : Type u) :=
  @Pushout.instSubsingleton_of_subsingleton_of_nonempty
    PUnit' PUnit' (ULift.{u} Bool) (fun _ => PUnit'.unit) (fun _ => PUnit'.unit) _ _ _

/-- `Sphere2` has at most one element. -/
noncomputable instance subsingletonSphere2 : Subsingleton (Sphere2 : Type u) :=
  @Pushout.instSubsingleton_of_subsingleton_of_nonempty
    PUnit' PUnit' Circle (fun _ => PUnit'.unit) (fun _ => PUnit'.unit) _ _ _

/-! ## Path connectivity

`Sphere2` is path-connected, as a suspension of a type with an element.
-/

/-- PUnit' is path-connected (trivially, it has one point). -/
theorem punit_isPathConnected : IsPathConnected PUnit'.{u} := by
  intro a b
  cases a; cases b
  exact ⟨Path.refl _⟩

/-- `Sphere2` is path-connected. -/
theorem sphere2_isPathConnected : IsPathConnected Sphere2 := by
  -- Sphere2 = Pushout PUnit' PUnit' Circle
  -- Both PUnit' components are path-connected, and Circle is nonempty
  exact Pushout.isPathConnected_of_components
    punit_isPathConnected
    punit_isPathConnected
    inferInstance

/-! ## Fundamental Group of PUnit' is Trivial -/

/-- The loop space at the unique point of PUnit'. -/
abbrev PUnitLoopSpace : Type u := LoopSpace PUnit'.{u} PUnit'.unit

/-- Every loop in PUnit' is refl (there's only one point). -/
theorem punit_loop_is_refl (p : PUnitLoopSpace) : p.toEq = Eq.refl PUnit'.unit := by
  rfl

/-- **PUnit' set theorem**: Parallel paths in PUnit' are RwEq.
PUnit' is a proposition (has at most one element), so it's trivially a set. -/
noncomputable def punit_pathEq
    {a b : PUnit'.{u}} (p q : Path.{u} a b) : RwEq.{u} p q :=
  (isHSet_of_subsingleton (A := PUnit'.{u})).rweq p q

/-- Any two loops in PUnit' are RwEq. -/
noncomputable def punit_loops_rweq
    (p q : PUnitLoopSpace.{u}) : RwEq.{u} p q :=
  punit_pathEq p q

/-- π₁(PUnit') has exactly one element (the trivial group). -/
theorem punit_pi1_trivial :
    ∀ (α : π₁(PUnit'.{u}, (PUnit'.unit : PUnit'.{u}))), α = Quot.mk _ (Path.refl _) := by
  intro α
  induction α using Quot.ind with
  | _ p =>
    apply Quot.sound
    exact (punit_loops_rweq p (Path.refl _) : rwEqRel _ _ _ p (Path.refl _))

/-- The trivial group structure: π₁(PUnit') ≃ Unit. -/
noncomputable def punit_pi1_equiv_unit :
    SimpleEquiv (π₁(PUnit'.{u}, (PUnit'.unit : PUnit'.{u}))) Unit where
  toFun := fun _ => ()
  invFun := fun _ => Quot.mk _ (Path.refl _)
  left_inv := by
    intro α
    exact (punit_pi1_trivial α).symm
  right_inv := by
    intro u
    cases u
    rfl

/-! ## The pushout square

`Sphere2` is the pushout of the two constant maps `Circle → PUnit'`:
```
    S¹ ───g──→ PUnit'
    │           │
    f           inr
    │           │
    ▼           ▼
  PUnit' ─inl→ Σ(S¹)
```
-/

/-- The constant map from Circle to PUnit'. -/
noncomputable def circleToNorth : Circle → PUnit'.{u} := fun _ => PUnit'.unit

/-- The constant map from Circle to PUnit'. -/
noncomputable def circleToSouth : Circle → PUnit'.{u} := fun _ => PUnit'.unit

/-! ## The two inclusions of π₁(PUnit') are trivial -/

/-- congrArg of any function applied to refl is refl. -/
theorem congrArg_refl_eq_refl {A B : Type u} (f : A → B) (a : A) :
    Path.congrArg f (Path.refl a) = Path.refl (f a) := rfl

/-- Pushout.inlPath of refl is refl. -/
theorem inlPath_refl_eq_refl {A B C : Type u} {f : C → A} {g : C → B} (a : A) :
    Pushout.inlPath (Path.refl a) = Path.refl (Pushout.inl a : Pushout A B C f g) := rfl

/-- Pushout.inrPath of refl is refl. -/
theorem inrPath_refl_eq_refl {A B C : Type u} {f : C → A} {g : C → B} (b : B) :
    Pushout.inrPath (Path.refl b) = Path.refl (Pushout.inr b : Pushout A B C f g) := rfl

/-- The conjugate of refl by glue is RwEq to refl.
    trans (glue c) (trans refl (symm (glue c))) ≈ refl -/
noncomputable def glue_conj_refl_rweq {A B C : Type u} {f : C → A} {g : C → B} (c : C) :
    RwEq (Path.trans (Pushout.glue c)
           (Path.trans (Path.refl _) (Path.symm (Pushout.glue c))))
         (Path.refl (Pushout.inl (f c) : Pushout A B C f g)) := by
  -- trans (glue c) (trans refl (symm (glue c)))
  -- ≈ trans (glue c) (symm (glue c))   by refl_left
  -- ≈ refl                              by inv_right
  apply rweq_trans
  · apply rweq_trans_congr_right
    path_simp  -- refl · X ≈ X
  · path_cancel_right  -- p · p⁻¹ ≈ refl

/-- For any element α : π₁(PUnit', PUnit'.unit), its image under the left inclusion
    into the pushout's fundamental group is the identity element. -/
theorem trivial_left_inclusion
    {C : Type u} {f : C → PUnit'.{u}} {g : C → PUnit'.{u}} (c₀ : C)
    (α : π₁(PUnit'.{u}, (PUnit'.unit : PUnit'.{u}))) :
    (Quot.lift
      (fun p => Quot.mk _ (Pushout.inlPath p))
      (fun _ _ hp => Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl
      (rweq_of_rweqProp hp))))
      α : π₁(Pushout PUnit'.{u} PUnit'.{u} C f g, Pushout.inl (f c₀))) =
    Quot.mk _ (Path.refl _) := by
  -- Since α : π₁(PUnit'), we have α = Quot.mk _ refl
  have hα := punit_pi1_trivial α
  rw [hα]
  -- Now we need: Quot.mk _ (inlPath refl) = Quot.mk _ refl
  -- This is definitional since inlPath refl = refl
  rfl

/-- For any element β : π₁(PUnit', PUnit'.unit), its conjugated image
    (via glue · inrPath · glue⁻¹) is the identity element. -/
theorem trivial_right_inclusion
    {C : Type u} {f : C → PUnit'.{u}} {g : C → PUnit'.{u}} (c₀ : C)
    (β : π₁(PUnit'.{u}, (PUnit'.unit : PUnit'.{u}))) :
    (Quot.lift
      (fun q => Quot.mk _ (Path.trans
          (Pushout.glue c₀)
          (Path.trans (Pushout.inrPath q)
            (Path.symm (Pushout.glue c₀)))))
      (fun _ _ hq => Quot.sound (rweqProp_of_rweq (
        rweq_trans_congr_right _ (rweq_trans_congr_left _
          (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hq))))))
      β : π₁(Pushout PUnit'.{u} PUnit'.{u} C f g, Pushout.inl (f c₀))) =
    Quot.mk _ (Path.refl _) := by
  -- Since β : π₁(PUnit'), we have β = Quot.mk _ refl
  have hβ := punit_pi1_trivial β
  rw [hβ]
  -- Now we need: Quot.mk _ (trans (glue c₀) (trans (inrPath refl) (symm (glue c₀))))
  -- = Quot.mk _ refl
  -- inrPath refl = refl
  show Quot.mk _ (Path.trans (Pushout.glue c₀)
    (Path.trans (Path.refl _) (Path.symm (Pushout.glue c₀)))) = Quot.mk _ (Path.refl _)
  apply Quot.sound
  exact rweqProp_of_rweq (glue_conj_refl_rweq c₀)

/-- Every element of `π₁(Sphere2)` is the class of `refl`, because `Sphere2` has one
    element (`subsingletonSphere2`).  The Seifert-van Kampen theorem isn't used, and the
    statement says nothing about the topological 2-sphere. -/
theorem sphere2_pi1_trivial :
    ∀ (α : π₁(Sphere2.{u}, (basepoint : Sphere2.{u}))), α = Quot.mk _ (Path.refl _) := by
  exact pi1_trivial_of_subsingleton (A := Sphere2.{u}) (a := (basepoint : Sphere2.{u}))

/-- `π₁(Sphere2)` has one element; see `sphere2_pi1_trivial`. -/
noncomputable def sphere2_pi1_equiv_unit :
    SimpleEquiv (π₁(Sphere2.{u}, (basepoint : Sphere2.{u}))) Unit where
  toFun := fun _ => ()
  invFun := fun _ => Quot.mk _ (Path.refl _)
  left_inv := by
    intro α
    exact (sphere2_pi1_trivial α).symm
  right_inv := by
    intro u
    cases u
    rfl

/-! ## π₂(S²) via Higher Homotopy Groups

Using the higher homotopy infrastructure, we can also analyze π₂(S²).
In the computational paths framework with the ω-groupoid structure,
π₂ of any type becomes trivial due to contractibility at level 3.
-/

-- Import is already available from PushoutPaths -> OmegaGroupoid
open HigherHomotopy in
/-- π₂(S²) is trivial in the computational paths framework.

    In classical homotopy theory, π₂(S²) = ℤ. However, in our setting,
    `contractibility₃` (all parallel 2-cells are connected by a 3-cell) implies that every
    2-loop is equivalent to the identity.

    This reflects the fact that our framework models the "truncated"
    or "set-level" view of homotopy theory, where higher structure
    collapses due to proof irrelevance at the meta level. -/
theorem sphere2_pi2_trivial :
    ∀ (α : π₂(Sphere2, basepoint)), α = PiTwo.id := by
  intro α
  induction α using Quotient.ind
  apply Quotient.sound
  -- By contractibility₃, any 2-loop is equivalent to the identity 2-loop
  exact ⟨OmegaGroupoid.contractibility₃ _ _⟩

/-- π₂(S²) ≃ 1 in the computational paths framework. -/
noncomputable def sphere2_pi2_equiv_unit :
    SimpleEquiv (π₂(Sphere2, basepoint)) Unit where
  toFun := fun _ => ()
  invFun := fun _ => HigherHomotopy.PiTwo.id
  left_inv := by
    intro α
    exact (sphere2_pi2_trivial α).symm
  right_inv := by
    intro u
    cases u
    rfl

end Sphere2

/-! ## Summary

- `Circle` and `Sphere2` have one element each.
- `π₁(Sphere2)` has one element, because `Sphere2` has one.
- `π₂(Sphere2)` has one element, because any two parallel 2-cells are joined by a 3-cell.

For the topological sphere, π₂(S²) is ℤ, so `Sphere2` doesn't have its homotopy type.
-/

end Path
end ComputationalPaths
