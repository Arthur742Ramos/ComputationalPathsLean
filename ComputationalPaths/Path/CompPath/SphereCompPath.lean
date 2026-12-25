/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.CompPath.SuspensionSpace
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Homotopy.Sets
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# The 2-sphere via computational path pushouts

Defines S² as the suspension of the computational-path circle.  A quotient type in Lean has no
higher paths, so this type has one point, and its fundamental group is trivial for that reason.
A 2-sphere with a nontrivial second homotopy group is not constructed here.

## Key Results

- `Sphere2CompPath`: suspension of `CircleCompPath`.
- `sphere2CompPath_path`: any two points of S² are connected by a `Path`.
- `sphere2CompPath_pi1_equiv_unit`: π₁(S²) ≃ 1 (Unit).
- `sphere2CompPath_merid_symm_ne_refl`: a meridian followed by its inverse is not the reflexive
  path, although the two are related by `RwEq`.

## References

- Suspension as pushout of unit types.
- Computational paths framework.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

universe u

/-! ## The 2-sphere as suspension of the computational circle -/

/-- The 2-sphere as suspension of the computational circle. -/
noncomputable def Sphere2CompPath : Type u :=
  SuspensionCompPath CircleCompPath

namespace Sphere2CompPath

/-! ## Basepoints -/

/-- North pole of S². -/
noncomputable def north : Sphere2CompPath :=
  PushoutCompPath.inl PUnit'.unit

/-- South pole of S². -/
noncomputable def south : Sphere2CompPath :=
  PushoutCompPath.inr PUnit'.unit

/-- Meridian from north to south. -/
noncomputable def merid (x : CircleCompPath) : Path (north : Sphere2CompPath) south :=
  PushoutCompPath.glue (A := PUnit') (B := PUnit') (C := CircleCompPath)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) x

/-- Basepoint of S² (north pole). -/
noncomputable def basepoint : Sphere2CompPath := north

noncomputable instance : Nonempty Sphere2CompPath := ⟨basepoint⟩

/-! ## Subsingleton and π₁ triviality -/

noncomputable instance : Subsingleton Sphere2CompPath where
  allEq x y := by
    refine Quot.inductionOn x ?_
    intro x'
    refine Quot.inductionOn y ?_
    intro y'
    cases x' <;> cases y' <;>
      first
        | rfl
        | exact
            Quot.sound
              (PushoutCompPathRel.glue
                (A := PUnit') (B := PUnit') (C := CircleCompPath)
                (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit)
                circleCompPathBase)
        | exact
            (Quot.sound
              (PushoutCompPathRel.glue
                (A := PUnit') (B := PUnit') (C := CircleCompPath)
                (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit)
                circleCompPathBase)).symm

/-- Any two points of S² are connected by a computational path. -/
noncomputable def sphere2CompPath_path (x y : Sphere2CompPath) : Path x y :=
  Path.stepChain (Subsingleton.elim x y)

/-! ## Paths between points -/

theorem sphere2CompPath_basepoint_eq_north :
    (basepoint : Sphere2CompPath) = north := by
  rfl

theorem sphere2CompPath_merid_at_base :
    merid circleCompPathBase =
      PushoutCompPath.glue (A := PUnit') (B := PUnit') (C := CircleCompPath)
        (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) circleCompPathBase := by
  rfl

theorem sphere2CompPath_north_to_south :
    Nonempty (Path (north : Sphere2CompPath) south) :=
  ⟨sphere2CompPath_path north south⟩

theorem sphere2CompPath_basepoint_to_south :
    Nonempty (Path (basepoint : Sphere2CompPath) south) :=
  ⟨sphere2CompPath_path basepoint south⟩

theorem sphere2CompPath_south_to_basepoint :
    Nonempty (Path south (basepoint : Sphere2CompPath)) :=
  ⟨sphere2CompPath_path south basepoint⟩

theorem sphere2CompPath_path_from_north (x : Sphere2CompPath) :
    Nonempty (Path (north : Sphere2CompPath) x) :=
  ⟨sphere2CompPath_path north x⟩

theorem sphere2CompPath_path_to_north (x : Sphere2CompPath) :
    Nonempty (Path x (north : Sphere2CompPath)) :=
  ⟨sphere2CompPath_path x north⟩

theorem sphere2CompPath_path_refl (x : Sphere2CompPath) :
    Nonempty (Path x x) :=
  ⟨Path.refl x⟩

theorem sphere2CompPath_path_symm {x y : Sphere2CompPath} (p : Path x y) :
    Nonempty (Path y x) :=
  ⟨Path.symm p⟩

theorem sphere2CompPath_path_trans {x y z : Sphere2CompPath}
    (p : Path x y) (q : Path y z) : Nonempty (Path x z) :=
  ⟨Path.trans p q⟩

/-- Composition of paths in the 2-sphere is associative up to `RwEq`. -/
noncomputable def sphere2CompPath_path_trans_assoc_rweq {w x y z : Sphere2CompPath}
    (p : Path w x) (q : Path x y) (r : Path y z) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  rweq_tt p q r

theorem sphere2CompPath_path_trans_assoc {w x y z : Sphere2CompPath}
    (p : Path w x) (q : Path x y) (r : Path y z) :
    Path.trans (Path.trans p q) r = Path.trans p (Path.trans q r) :=
  Path.trans_assoc p q r

/-- The reflexive path is a left unit in the 2-sphere up to `RwEq`. -/
noncomputable def sphere2CompPath_path_trans_refl_left_rweq {x y : Sphere2CompPath}
    (p : Path x y) : RwEq (Path.trans (Path.refl x) p) p :=
  rweq_cmpA_refl_left p

theorem sphere2CompPath_path_trans_refl_left {x y : Sphere2CompPath}
    (p : Path x y) : Path.trans (Path.refl x) p = p :=
  Path.trans_refl_left p

/-- The reflexive path is a right unit in the 2-sphere up to `RwEq`. -/
noncomputable def sphere2CompPath_path_trans_refl_right_rweq {x y : Sphere2CompPath}
    (p : Path x y) : RwEq (Path.trans p (Path.refl y)) p :=
  rweq_cmpA_refl_right p

theorem sphere2CompPath_path_trans_refl_right {x y : Sphere2CompPath}
    (p : Path x y) : Path.trans p (Path.refl y) = p :=
  Path.trans_refl_right p

/-- A path in the 2-sphere cancels with its inverse on the left of a composite. -/
noncomputable def sphere2CompPath_path_cancel_right_rweq {x y z : Sphere2CompPath}
    (p : Path x y) (q : Path y z) :
    RwEq (Path.trans (Path.symm p) (Path.trans p q)) q :=
  rweq_of_step (Step.trans_cancel_right p q)

/-- A meridian followed by its inverse is related to the reflexive path by `RwEq`. -/
noncomputable def sphere2CompPath_merid_symm_rweq (x : CircleCompPath) :
    RwEq (Path.trans (merid x) (Path.symm (merid x))) (Path.refl north) :=
  rweq_of_step (Step.trans_symm (merid x))

/-- The two paths of `sphere2CompPath_merid_symm_rweq` are not equal: the first has two steps and
the second has none. -/
theorem sphere2CompPath_merid_symm_ne_refl (x : CircleCompPath) :
    Path.trans (merid x) (Path.symm (merid x)) ≠ Path.refl north := by
  intro h
  have h' := _root_.congrArg Path.steps h
  exact List.cons_ne_nil _ _ h'

/-- The fundamental group of S² is trivial. -/
theorem sphere2CompPath_pi1_trivial :
    ∀ (α : π₁(Sphere2CompPath, (basepoint : Sphere2CompPath))),
      α = Quot.mk _ (Path.refl _) := by
  exact pi1_trivial_of_subsingleton (A := Sphere2CompPath) (a := basepoint)

/-- π₁(S²) ≃ 1 (the trivial group). -/
noncomputable def sphere2CompPath_pi1_equiv_unit :
    SimpleEquiv (π₁(Sphere2CompPath, (basepoint : Sphere2CompPath))) Unit where
  toFun := fun _ => ()
  invFun := fun _ => Quot.mk _ (Path.refl _)
  left_inv := by
    intro α
    exact (sphere2CompPath_pi1_trivial α).symm
  right_inv := by
    intro u
    cases u
    rfl

end Sphere2CompPath
end CompPath
end Path
end ComputationalPaths
