/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutPaths.Encoding

/-!
# Seifert-van Kampen with the full amalgamated product

The version of the theorem whose target satisfies the group laws.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

open Pushout
open Wedge
universe u v
variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

section SVK

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}
variable (a₀ : A) (b₀ : B) (c₀ : C)
variable (hf : Path (f c₀) a₀) (hg : Path (g c₀) b₀)
variable (hA : CompPath.IsPathConnected A)
variable (hB : CompPath.IsPathConnected B)
variable (hC : CompPath.IsPathConnected C)

/-! ## Full (Free-Group-Reduced) SVK Target

`AmalgamatedWords` quotients only by the amalgamation relation and is not a
group.  The amalgamated free product of groups also needs the group laws of the
factors (combine adjacent letters from one side, remove identity letters).  This is
`FullAmalgamatedFreeProduct`, the quotient by `FullAmalgEquiv`.

For the quotient `PathRwQuot` used here, both sides of the resulting equivalence have
one element.
-/

section FullSVK

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B} (c₀ : C)

-- Provide additive structure on π₁ used by `FreeGroupStep`/`FullAmalgEquiv`.
-- This is local to this section to avoid polluting global instance search.
noncomputable local instance : Add (π₁(A, f c₀)) := ⟨piOneMul⟩
noncomputable local instance : Zero (π₁(A, f c₀)) := ⟨Quot.mk _ (Path.refl (f c₀))⟩
noncomputable local instance : Add (π₁(B, g c₀)) := ⟨piOneMul⟩
noncomputable local instance : Zero (π₁(B, g c₀)) := ⟨Quot.mk _ (Path.refl (g c₀))⟩

/-- The full SVK target type for this pushout: amalgamation + free reduction. -/
abbrev PushoutFullAmalgamatedFreeProduct : Type u :=
  FullAmalgamatedFreeProduct (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
    (piOneFmap c₀) (piOneGmap c₀)

/-- Left injection of π₁(A) into π₁(Pushout) (at basepoint `inl (f c₀)`). -/
noncomputable def pushoutPiOneInl :
    π₁(A, f c₀) → π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift
    (fun p => Quot.mk _ (Pushout.inlPath p))
    (fun _ _ hp =>
      Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl (rweq_of_rweqProp hp))))

/-- Right injection of π₁(B) into π₁(Pushout), conjugated by `glue` to match basepoint `inl (f c₀)`. -/
noncomputable def pushoutPiOneInr :
    π₁(B, g c₀) → π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift
    (fun q => Quot.mk _ (Path.trans
        (Pushout.glue c₀)
        (Path.trans (Pushout.inrPath q)
          (Path.symm (Pushout.glue c₀)))))
    (fun _ _ hq => Quot.sound (rweqProp_of_rweq (
      rweq_trans_congr_right _ (rweq_trans_congr_left _
        (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hq))))))

theorem pushoutPiOneInl_mul (α β : π₁(A, f c₀)) :
    pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (piOneMul α β) =
      piOneMul
        (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α)
        (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β) := by
  induction α using Quot.ind with
  | _ p =>
    induction β using Quot.ind with
    | _ q =>
      change Quot.mk _ (Pushout.inlPath (Path.trans p q)) =
        Quot.mk _ (Path.trans (Pushout.inlPath p) (Pushout.inlPath q))
      apply Quot.sound
      simp [Pushout.inlPath]
      exact rweqProp_of_rweq (RwEq.refl _)

theorem pushoutPiOneInl_zero :
    pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(A, f c₀)) =
      Quot.mk _ (Path.refl (Pushout.inl (f c₀))) := by
  change Quot.mk _ (Pushout.inlPath (Path.refl (f c₀))) =
    Quot.mk _ (Path.refl (Pushout.inl (f c₀)))
  apply Quot.sound
  exact rweqProp_of_rweq (RwEq.refl _)

theorem pushoutPiOneInr_mul (β₁ β₂ : π₁(B, g c₀)) :
    pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (piOneMul β₁ β₂) =
      piOneMul
        (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β₁)
        (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β₂) := by
  induction β₁ using Quot.ind with
  | _ p =>
    induction β₂ using Quot.ind with
    | _ q =>
      let glue₀ := Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      change Quot.mk _ (Path.trans glue₀
        (Path.trans
          (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.trans p q))
          (Path.symm glue₀))) =
        Quot.mk _ (Path.trans
          (Path.trans glue₀
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
              (Path.symm glue₀)))
          (Path.trans glue₀
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
              (Path.symm glue₀))))
      apply Quot.sound
      -- Expand conjugation and reassociate/cancel to match the conjugate of `p ⋅ q`.
      -- This is standard: (g p g⁻¹) ⋅ (g q g⁻¹) = g (p ⋅ q) g⁻¹.
      -- Use congrArg on trans plus associativity and inverse cancellation.
      -- First, rewrite `inrPath (p ⋅ q)` to `inrPath p ⋅ inrPath q`.
      have hinr :
          RwEq
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.trans p q))
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)) := by
        simp [Pushout.inrPath]
        exact RwEq.refl _

      -- Now compare the two conjugation composites up to RwEq.
      -- Right side is:
      -- (glue ⋅ inrPath p ⋅ glue⁻¹) ⋅ (glue ⋅ inrPath q ⋅ glue⁻¹)
      -- = glue ⋅ inrPath p ⋅ (glue⁻¹ ⋅ glue) ⋅ inrPath q ⋅ glue⁻¹
      -- = glue ⋅ (inrPath p ⋅ inrPath q) ⋅ glue⁻¹
      -- = glue ⋅ inrPath (p ⋅ q) ⋅ glue⁻¹
      -- by `hinr`.
      -- We prove this with associativity + inverse cancellation.
      have hcancel :
          RwEq
            (Path.trans (Path.symm glue₀) glue₀)
            (Path.refl (Pushout.inr (A := A) (B := B) (C := C) (f := f) (g := g) (g c₀))) := by
        simpa using rweq_cmpA_inv_left glue₀

      -- Start from the RHS composite and rewrite to the LHS form.
      -- We'll build the chain in the direction needed by `Quot.sound`.
      -- (Since `RwEq` is symmetric/transitive, direction is flexible.)
      -- Target:
      -- glue ⋅ inrPath (p ⋅ q) ⋅ glue⁻¹
      -- ≈ (glue ⋅ inrPath p ⋅ glue⁻¹) ⋅ (glue ⋅ inrPath q ⋅ glue⁻¹)
      -- We show the latter rewrites to the former.
      -- Note: `rweq_tt` is associativity of `Path.trans`.
      have hassoc1 :
          RwEq
            (Path.trans
              (Path.trans glue₀
                (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                  (Path.symm glue₀)))
              (Path.trans glue₀
                (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀))))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans (Path.symm glue₀)
                  (Path.trans glue₀
                    (Path.trans
                      (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                      (Path.symm glue₀)))))) := by
        -- pull out the leading `glue₀`, then reassociate inside
        have h₁ :=
          (rweq_tt
            glue₀
            (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
              (Path.symm glue₀))
            (Path.trans glue₀
              (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                (Path.symm glue₀))))
        have h₂ :=
          (rweq_tt
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
            (Path.symm glue₀)
            (Path.trans glue₀
              (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                (Path.symm glue₀))))
        exact RwEq.trans h₁ (rweq_trans_congr_right glue₀ h₂)

      have hassoc2 :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans (Path.symm glue₀)
                  (Path.trans glue₀
                    (Path.trans
                      (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                      (Path.symm glue₀))))))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.trans (Path.symm glue₀) glue₀)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀))))) := by
        -- reassociate the middle `symm glue₀ ⋅ (glue₀ ⋅ ...)`
        have h :=
          (rweq_tt
            (Path.symm glue₀)
            glue₀
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
              (Path.symm glue₀))).symm
        exact rweq_trans_congr_right glue₀ (rweq_trans_congr_right
          (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p) h)

      have hmid :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.trans (Path.symm glue₀) glue₀)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀)))))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.refl _)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀))))) := by
        -- replace `(symm glue₀ ⋅ glue₀)` by `refl` inside the composite
        have h₁ :
            RwEq
              (Path.trans
                (Path.trans (Path.symm glue₀) glue₀)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀)))
              (Path.trans
                (Path.refl _)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀))) :=
          rweq_trans_congr_left _ hcancel
        exact rweq_trans_congr_right glue₀ (rweq_trans_congr_right
          (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p) h₁)

      have hmid2 :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.refl _)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀)))))
            (Path.trans glue₀
              (Path.trans
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q))
                (Path.symm glue₀))) := by
        -- remove the middle `refl`, then reassociate
        have h₁ :
            RwEq
              (Path.trans
                (Path.refl _)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀)))
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                (Path.symm glue₀)) :=
          rweq_cmpA_refl_left _
        have h₁' :
            RwEq
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.refl _)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀))))
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀))) :=
          rweq_trans_congr_right _ h₁
        have h₂ :=
          (rweq_tt
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
            (Path.symm glue₀)).symm
        exact RwEq.trans (rweq_trans_congr_right glue₀ h₁') (rweq_trans_congr_right glue₀ h₂)

      -- Finally replace `inrPath p ⋅ inrPath q` by `inrPath (p ⋅ q)`.
      have hfin :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q))
                (Path.symm glue₀)))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.trans p q))
                (Path.symm glue₀))) := by
        exact rweq_trans_congr_right glue₀ (rweq_trans_congr_left _ (rweq_symm hinr))
      -- Chain everything together.
      -- The chain above rewrites the product of conjugates into the conjugate of `p ⋅ q`,
      -- so we take `symm` to match the goal's direction.
      exact rweqProp_of_rweq <|
        (RwEq.trans hassoc1
            (RwEq.trans hassoc2
              (RwEq.trans hmid (RwEq.trans hmid2 hfin)))).symm

theorem pushoutDecode_consLeft (α : π₁(A, f c₀)) (rest : PushoutCode A B C f g c₀) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (.consLeft α rest) =
      piOneMul
        (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α)
        (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ rest) := by
  simp [pushoutDecode, pushoutPiOneInl]

theorem pushoutDecode_consRight (β : π₁(B, g c₀)) (rest : PushoutCode A B C f g c₀) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (.consRight β rest) =
      piOneMul
        (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β)
        (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ rest) := by
  simp [pushoutDecode, pushoutPiOneInr]

theorem pushoutPiOneInr_zero :
    pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(B, g c₀)) =
      Quot.mk _ (Path.refl (Pushout.inl (f c₀))) := by
  change Quot.mk _ (Path.trans
      (Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀)
      (Path.trans
        (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.refl (g c₀)))
        (Path.symm (Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀)))) =
    Quot.mk _ (Path.refl (Pushout.inl (f c₀)))
  -- Conjugation of the identity loop is the identity.
  apply Quot.sound
  let glue₀ := Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  have hinr :
      RwEq
        (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.refl (g c₀)))
        (Path.refl (Pushout.inr (A := A) (B := B) (C := C) (f := f) (g := g) (g c₀))) := by
    simp [Pushout.inrPath]
    exact RwEq.refl _
  -- Reduce glue ⋅ refl ⋅ glue⁻¹ to refl.
  have hstep :
      RwEq
        (Path.trans glue₀
          (Path.trans
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.refl (g c₀)))
            (Path.symm glue₀)))
        (Path.trans glue₀ (Path.symm glue₀)) := by
    exact rweq_trans_congr_right _ (rweq_trans_congr_left _ hinr)
  exact rweqProp_of_rweq (RwEq.trans hstep (rweq_cmpA_inv_right glue₀))

theorem pushoutDecode_respects_freeGroupStep
    {w₁ w₂ : PushoutCode A B C f g c₀}
    (h : FreeProductWord.FreeGroupStep w₁ w₂) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w₁ =
      pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w₂ := by
  induction h with
  | combineLeft x y rest =>
      -- decode(x · (y · rest)) = decode((x+y) · rest)
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f)
        (g := g) c₀ x (.consLeft y rest)]
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y rest]
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) rest]
      have hx :
          pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) =
            piOneMul
              (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x)
              (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y) := by
        -- `x + y` is `piOneMul x y` by the local `Add` instance.
        exact (pushoutPiOneInl_mul (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x y)
      rw [hx]
      exact (piOneMul_assoc _ _ _).symm
  | combineRight x y rest =>
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f)
        (g := g) c₀ x (.consRight y rest)]
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y rest]
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) rest]
      have hx :
          pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) =
            piOneMul
              (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x)
              (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y) := by
        exact (pushoutPiOneInr_mul (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x y)
      rw [hx]
      exact (piOneMul_assoc _ _ _).symm
  | removeLeftZero rest =>
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(A,
        f c₀)) rest]
      have hz :
          pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(A, f c₀)) =
            Quot.mk _ (Path.refl (Pushout.inl (f c₀))) :=
        pushoutPiOneInl_zero (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      rw [hz]
      exact piOneMul_refl_left _
  | removeRightZero rest =>
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(B,
        g c₀)) rest]
      have hz :
          pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(B, g c₀)) =
            Quot.mk _ (Path.refl (Pushout.inl (f c₀))) :=
        pushoutPiOneInr_zero (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      rw [hz]
      exact piOneMul_refl_left _
  | congrLeft x _ ih =>
      simpa [pushoutDecode_consLeft] using
        _root_.congrArg
          (piOneMul (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x)) ih
  | congrRight y _ ih =>
      simpa [pushoutDecode_consRight] using
        _root_.congrArg
          (piOneMul (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y)) ih

/-- Decode at the *full* amalgamated free product level (amalgamation + free group reduction). -/
noncomputable def pushoutDecodeFullAmalg
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] :
    FullAmalgamatedFreeProduct (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
      (piOneFmap c₀) (piOneGmap c₀) →
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀) (by
    intro w₁ w₂ h
    induction h with
    | refl _ => rfl
    | amalg hr =>
        cases hr with
        | amalgLeftToRight hh pre suf =>
            have hl : FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
                      FreeProductWord.consLeft (piOneFmap c₀ hh) suf := rfl
            have hr' :
              FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                       FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            simp only [FreeProductWord.singleLeft, FreeProductWord.singleRight, hl, hr']
            rw [pushoutDecode_concat, pushoutDecode_concat]
            apply _root_.congrArg (piOneMul (pushoutDecode c₀ pre))
            exact pushoutDecode_respects_amalg (A := A) (B := B) (C := C) (f := f)
              (g := g) c₀ hh suf
        | amalgRightToLeft hh pre suf =>
            have hl :
              FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                      FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            have hr' :
              FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
                       FreeProductWord.consLeft (piOneFmap c₀ hh) suf := rfl
            simp only [FreeProductWord.singleLeft, FreeProductWord.singleRight, hl, hr']
            rw [pushoutDecode_concat, pushoutDecode_concat]
            apply _root_.congrArg (piOneMul (pushoutDecode c₀ pre))
            exact (pushoutDecode_respects_amalg (A := A) (B := B) (C := C) (f := f)
              (g := g) c₀ hh suf).symm
    | freeGroup hs =>
        exact pushoutDecode_respects_freeGroupStep (A := A) (B := B) (C := C) (f := f)
          (g := g) c₀ hs
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2)

/-- Encode into the full amalgamated free product by quotienting the word-level encode. -/
noncomputable def pushoutEncodeFullAmalg
    [HasPushoutSVKEncodeQuot A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      PushoutFullAmalgamatedFreeProduct (A := A) (B := B) (C := C) (f := f) (g := g) c₀ :=
  fun α => FullAmalgamatedFreeProduct.ofWord (pushoutEncodeQuot (A := A) (B := B) (C := C) (f := f)
    (g := g) c₀ α)

/-- Round-trip law: `encode ∘ decode` gives a *full-amalgamation-equivalent* word. -/
class HasPushoutSVKEncodeDecodeFull (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] : Prop where
  encode_decode_full :
    ∀ w : PushoutCode A B C f g c₀,
      FullAmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
        (pushoutEncodeQuotAxiom A B C f g c₀ (pushoutDecode c₀ w)) w

noncomputable instance (priority := 100) hasPushoutSVKEncodeDecodeFull_of_encodeDecode
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀] :
    HasPushoutSVKEncodeDecodeFull A B C f g c₀ where
  encode_decode_full := by
    intro w
    exact FullAmalgEquiv.of_amalgEquiv (pushoutEncodeDecodeAxiom (A := A) (B := B) (C := C) (f := f)
      (g := g) c₀ w)

/-- The equivalence between π₁(Pushout) and `FullAmalgamatedFreeProduct`, given an
encode map and the two round-trip laws.

**Degenerate**: `π₁` is the quotient `PathRwQuot`, whose loop classes are all equal, so
both sides have exactly one element for every pushout.  The hypotheses hold for that
reason alone
(`PushoutSVKInstances.CollapsedFullTarget.seifertVanKampenFullEquiv_collapsed`).  The
Seifert-van Kampen theorem with nontrivial groups is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def seifertVanKampenFullEquiv
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecodeFull A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (PushoutFullAmalgamatedFreeProduct (A := A) (B := B) (C := C) (f := f) (g := g) c₀) where
  toFun := pushoutEncodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  invFun := pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  left_inv := by
    intro α
    induction α using Quot.ind with
    | _ p =>
      simp only [pushoutEncodeFullAmalg, pushoutEncodeQuot, pushoutDecodeFullAmalg,
        FullAmalgamatedFreeProduct.ofWord]
      exact pushoutDecodeEncodeAxiom A B C f g c₀ p
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ w =>
      simp only [pushoutDecodeFullAmalg, pushoutEncodeFullAmalg, pushoutEncodeQuot,
        FullAmalgamatedFreeProduct.ofWord]
      apply Quot.sound
      exact HasPushoutSVKEncodeDecodeFull.encode_decode_full (A := A) (B := B) (C := C) (f := f)
        (g := g)
        (c₀ := c₀) w

end FullSVK

/-- Prop-level SVK interface: the *full* decode map (amalgamation + free reduction) is bijective.

This is an "encode-free" assumption: given bijectivity of `pushoutDecodeFullAmalg`,
we can construct an `encode` map by classical choice and recover the full SVK equivalence. -/
class HasPushoutSVKDecodeFullAmalgBijective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] : Prop where
  bijective :
    Function.Injective
        (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) ∧
      Function.Surjective
      (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀)

noncomputable instance (priority := 200) hasPushoutSVKDecodeFullAmalgBijective_of_encode
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecodeFull A B C f g c₀] :
    HasPushoutSVKDecodeFullAmalgBijective A B C f g c₀ where
  bijective := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      let e :=
        seifertVanKampenFullEquiv (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      calc
        x₁ = e.toFun (e.invFun x₁) := (e.right_inv x₁).symm
        _ = e.toFun (e.invFun x₂) := _root_.congrArg e.toFun h
        _ = x₂ := e.right_inv x₂
    · intro α
      let e :=
        seifertVanKampenFullEquiv (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      refine ⟨e.toFun α, e.left_inv α⟩

/-- Choice-based full SVK equivalence: requires only Prop-level bijectivity of full
decode.  Both sides have one element, as for `seifertVanKampenFullEquiv`. -/
noncomputable def seifertVanKampenFullEquiv_of_decodeFullAmalg_bijective
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeFullAmalgBijective A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (PushoutFullAmalgamatedFreeProduct (A := A) (B := B) (C := C) (f := f) (g := g) c₀) where
  toFun := by
    classical
    intro α
    exact
      Classical.choose
        ((HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  invFun := pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  left_inv := by
    classical
    intro α
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  right_inv := by
    classical
    intro x
    have hinj :
        Function.Injective
          (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) :=
      (HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f) (g := g)
            (c₀ := c₀)).1
    apply hinj
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x))

/-- Left inverse on words up to amalgamation:
`pushoutDecodeAmalg c₀ (pushoutEncodeAmalg c₀ α) = α`. -/
theorem pushoutDecodeAmalg_encodeAmalg (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀]
    (α : π₁(Pushout A B C f g, Pushout.inl (f c₀))) :
    pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α) = α := by
  induction α using Quot.ind with
  | _ p =>
    simp only [pushoutEncodeAmalg, pushoutEncodeQuot, pushoutDecodeAmalg,
      AmalgamatedWords.ofWord]
    exact pushoutDecodeEncodeAxiom A B C f g c₀ p

/-- `pushoutDecodeAmalg` is surjective assuming only the `decode ∘ encode` law. -/
theorem pushoutDecodeAmalg_surjective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀] :
    Function.Surjective
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  intro α
  refine ⟨pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α, ?_⟩
  exact pushoutDecodeAmalg_encodeAmalg A B C f g c₀ α

/-- `pushoutEncodeAmalg` is injective assuming only the `decode ∘ encode` law. -/
theorem pushoutEncodeAmalg_injective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀] :
    Function.Injective
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  -- `decode` is a left inverse of `encode`.
  refine (fun α₁ α₂ h => ?_)
  have h' :=
    _root_.congrArg
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) h
  simpa [pushoutDecodeAmalg_encodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) (c₀ := c₀)]
    using h'

/-- Right inverse on words up to amalgamation:
`pushoutEncodeAmalg c₀ (pushoutDecodeAmalg c₀ x) = x`. -/
theorem pushoutEncodeAmalg_decodeAmalg (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀]
    (x :
      AmalgamatedWords (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
        (piOneFmap c₀) (piOneGmap c₀)) :
    pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x) =
      x := by
  induction x using Quot.ind with
  | _ w =>
    simp only [pushoutDecodeAmalg, pushoutEncodeAmalg, pushoutEncodeQuot,
      AmalgamatedWords.ofWord]
    apply Quot.sound
    exact pushoutEncodeDecodeAxiom A B C f g c₀ w

/-- `pushoutEncodeAmalg` is surjective assuming only the `encode ∘ decode` law. -/
theorem pushoutEncodeAmalg_surjective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀] :
    Function.Surjective
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  intro x
  refine ⟨pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x, ?_⟩
  exact pushoutEncodeAmalg_decodeAmalg A B C f g c₀ x

/-- `pushoutDecodeAmalg` is injective assuming only the `encode ∘ decode` law. -/
theorem pushoutDecodeAmalg_injective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀] :
    Function.Injective
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  refine (fun x₁ x₂ h => ?_)
  have h' :=
    _root_.congrArg
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) h
  simpa [pushoutEncodeAmalg_decodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) (c₀ := c₀)]
    using h'

/-- Prop-level SVK interface: the *decode* map on words up to amalgamation is bijective.

**DEPRECATED**: This class is provably unsatisfiable for all types.
`AmalgEquiv` preserves word length, so `Quot.mk nil` and
`Quot.mk (consLeft 0 nil)` are distinct amalgam classes (word lengths 0 vs 1),
yet both decode to the identity in π₁. Therefore `pushoutDecodeAmalg` is never
injective and the bijectivity requirement cannot be satisfied.

Use `HasPushoutSVKDecodeFullAmalgBijective` instead, which quotients by
`FullAmalgEquiv` (amalgamation + free group reduction), collapsing
`consLeft 0 nil` to `nil`.

See
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKDecodeAmalgBijective_impossible`
for the formal impossibility proof. -/
-- DEPRECATED: Provably unsatisfiable — AmalgEquiv preserves word length.
class HasPushoutSVKDecodeAmalgBijective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] : Prop where
  bijective :
    Function.Injective
        (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) ∧
      Function.Surjective
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀)

noncomputable instance (priority := 200) hasPushoutSVKDecodeAmalgBijective_of_encode
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecode A B C f g c₀] :
    HasPushoutSVKDecodeAmalgBijective A B C f g c₀ where
  bijective :=
    ⟨pushoutDecodeAmalg_injective (A := A) (B := B) (C := C) (f := f) (g := g) c₀,
      pushoutDecodeAmalg_surjective (A := A) (B := B) (C := C) (f := f) (g := g) c₀⟩

/-- Choice-based equivalence with words up to amalgamation, from Prop-level bijectivity
of decode.
**Vacuous**: `HasPushoutSVKDecodeAmalgBijective` is false for all types. -/
noncomputable def seifertVanKampenEquiv_of_decodeAmalg_bijective
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀)) where
  toFun := by
    classical
    intro α
    exact
      Classical.choose
        ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  invFun := pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  left_inv := by
    classical
    intro α
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  right_inv := by
    classical
    intro x
    -- Use injectivity of decode and the chosen preimage equation.
    have hinj :
        Function.Injective
          (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) :=
      (HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f) (g := g)
            (c₀ := c₀)).1
    apply hinj
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x))

private noncomputable def quotRel {α : Sort u} (r : α → α → Prop) (hr : Equivalence r) :
    Quot r → Quot r → Prop :=
  fun q₁ q₂ =>
    Quot.liftOn q₁
      (fun a₁ =>
        Quot.liftOn q₂
          (fun a₂ => r a₁ a₂)
          (fun a₂ b₂ hab =>
            propext
              ⟨fun ha => Equivalence.trans hr ha hab,
               fun hb => Equivalence.trans hr hb (Equivalence.symm hr hab)⟩))
      (fun a₁ b₁ hab => by
        induction q₂ using Quot.inductionOn with
        | _ a₂ =>
            apply propext
            constructor
            · intro ha
              exact Equivalence.trans hr (Equivalence.symm hr hab) ha
            · intro hb
              exact Equivalence.trans hr hab hb)

private theorem rel_of_quot_mk_eq {α : Sort u} {r : α → α → Prop} (hr : Equivalence r) {a b : α} :
    Quot.mk r a = Quot.mk r b → r a b := by
  intro h
  have hrefl : quotRel r hr (Quot.mk r a) (Quot.mk r a) := by
    simpa [quotRel] using Equivalence.refl hr a
  have hab : quotRel r hr (Quot.mk r a) (Quot.mk r b) := by
    simpa [h] using hrefl
  simpa [quotRel] using hab

private theorem amalgEquiv_equivalence {G₁ G₂ H : Type u} (i₁ : H → G₁) (i₂ : H → G₂) :
    Equivalence (AmalgEquiv i₁ i₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact AmalgEquiv.refl w
  · intro w₁ w₂ h
    exact AmalgEquiv.symm h
  · intro w₁ w₂ w₃ h₁ h₂
    exact AmalgEquiv.trans h₁ h₂

/-- Choice-based encode into words up to amalgamation, derived from bijectivity of decode. -/
noncomputable def pushoutEncodeAmalg_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀) := by
  classical
  intro α
  exact
    Classical.choose
      ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
            (g := g) (c₀ := c₀)).2
        α)

/-- Round-trip: decode after the choice-based encode (at amalgam level) gives back the original. -/
theorem pushoutDecodeAmalg_encodeAmalg_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀]
    (α : π₁(Pushout A B C f g, Pushout.inl (f c₀))) :
    pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α) =
      α := by
  classical
  simpa [pushoutEncodeAmalg_of_decodeAmalg_bijective] using
    Classical.choose_spec
      ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
            (g := g) (c₀ := c₀)).2
        α)

/-- Choice-based encode at word level, derived from bijectivity of `pushoutDecodeAmalg`. -/
noncomputable def pushoutEncodeQuot_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      PushoutCode A B C f g c₀ := by
  classical
  intro α
  exact
    Classical.choose
      (Quot.exists_rep
        (pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α))

/-- Round-trip: decode after the choice-based word-level encode gives back the original. -/
theorem pushoutDecode_encodeQuot_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀]
    (α : π₁(Pushout A B C f g, Pushout.inl (f c₀))) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀ α) =
      α := by
  classical
  let x :
      AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀) :=
    pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  have hx :
      pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x = α :=
    pushoutDecodeAmalg_encodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  have hw :
      (Quot.mk _ (pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀ α) :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) =
        x := by
    simpa [pushoutEncodeQuot_of_decodeAmalg_bijective, x] using
      (Classical.choose_spec (Quot.exists_rep x))
  have h := hx
  rw [← hw] at h
  simpa [pushoutDecodeAmalg] using h

/-- Round-trip: the choice-based word-level encode is an amalgamation representative. -/
theorem pushoutEncodeQuot_decode_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀]
    (w : PushoutCode A B C f g c₀) :
    AmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
      (pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀
          (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w))
      w := by
  classical
  let α : π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w
  let x :
      AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀) :=
    pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  let w' : PushoutCode A B C f g c₀ :=
    pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀ α
  have hw' :
      (Quot.mk _ w' :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) =
        x := by
    simpa [pushoutEncodeQuot_of_decodeAmalg_bijective, w', x] using
      (Classical.choose_spec (Quot.exists_rep x))
  have hx :
      pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x = α :=
    pushoutDecodeAmalg_encodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  have hx0 :
      pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (Quot.mk _ w) = α := by
    simp [pushoutDecodeAmalg, α]
  have hinj :
      Function.Injective
        (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) :=
    (HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f) (g := g)
          (c₀ := c₀)).1
  have hxEq :
      x =
        (Quot.mk _ w :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) := by
    apply hinj
    exact hx.trans hx0.symm
  have hquot :
      (Quot.mk _ w' :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) =
        Quot.mk _ w :=
    hw'.trans hxEq
  exact
    rel_of_quot_mk_eq
      (r := AmalgEquiv (piOneFmap c₀) (piOneGmap c₀))
      (hr := amalgEquiv_equivalence (piOneFmap c₀) (piOneGmap c₀))
      hquot

/-- Recover the full SVK encode/decode package from Prop-level bijectivity of decode. -/
@[instance_reducible]
noncomputable def hasPushoutSVKEncodeData_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    HasPushoutSVKEncodeData A B C f g c₀ where
  encodeQuot := pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀
  decode_encode := by
    intro p
    simpa using
      pushoutDecode_encodeQuot_of_decodeAmalg_bijective A B C f g c₀ (Quot.mk _ p)
  encode_decode := by
    intro w
    simpa using pushoutEncodeQuot_decode_of_decodeAmalg_bijective A B C f g c₀ w

/-- Pushout equivalence for the genuine quotient, without free reduction.
**Vacuous**: `HasPushoutSVKEncodeDecode` is false for all types, by
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible`.
The Seifert-van Kampen theorem with content is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def seifertVanKampenEquiv
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecode A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀)) where
  toFun := pushoutEncodeAmalg c₀
  invFun := pushoutDecodeAmalg c₀
  left_inv := by
    intro α
    induction α using Quot.ind with
    | _ p =>
      simp only [pushoutEncodeAmalg, pushoutEncodeQuot, pushoutDecodeAmalg,
                 AmalgamatedWords.ofWord]
      exact pushoutDecodeEncodeAxiom A B C f g c₀ p
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ w =>
      simp only [pushoutDecodeAmalg, pushoutEncodeAmalg, pushoutEncodeQuot,
                 AmalgamatedWords.ofWord]
      apply Quot.sound
      exact pushoutEncodeDecodeAxiom A B C f g c₀ w

end SVK
end CompPath
end Path
end ComputationalPaths
