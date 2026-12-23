import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring

/-!
# Localization path infrastructure

This module has two notions.

`PathReflectingFunction` is a function on a type together with a choice, for every path
between two values, of a path between the arguments. It isn't a localization: the function
is injective (`obj_injective`), it has no unit, no class of arrows is inverted, and it
needn't be idempotent. The action on paths is accompanied by explicit `Step` witnesses
showing:

1. path preservation (`mapPath p ▷ congrArg obj p`), and
2. path reflection (`mapPath (reflectPath q) ▷* q`).

`ReflectiveLocalization` is a localization of an ordered set: a monotone function with a unit
`a ≤ L a` that is idempotent. It inverts the arrows `a ≤ b` with `L a = L b`, and every function
that does so too factors through it (`factorPath`). Except in trivial cases it isn't a
`PathReflectingFunction` (`not_pathReflectingFunction`).

The example is the localization of the subgroups of an abelian group at the powers of `n`: a
subgroup goes to the elements with a multiple `nᵏ x` in it. For `n = 2` it sends the subgroup
of the multiples of 4 in `ℤ` to `ℤ` (`saturation_four`), but not that of the multiples of 3
(`saturation_three`).

## References

- Borceux, "Handbook of Categorical Algebra 1", Chapter 5 and "Handbook 2", Section 4.2
-/

namespace ComputationalPaths
namespace Localization

open Path
open Path.Step

universe u v

/-- A function `obj` with a path between `a` and `b` for every path between `obj a` and `obj b`.
Such a function is injective. It isn't a localization; see `ReflectiveLocalization`. -/
structure PathReflectingFunction (A : Type u) where
  /-- Action on objects. -/
  obj : A → A
  /-- Reflection of localized paths back to source paths. -/
  reflectPath : {a b : A} → Path (obj a) (obj b) → Path a b
  /-- Step witness that reflected paths map back to the original localized path. -/
  reflect_step :
    ∀ {a b : A} (q : Path (obj a) (obj b)),
      Path.Step (Path.congrArg obj (reflectPath q)) q

namespace PathReflectingFunction

variable {A : Type u} (L : PathReflectingFunction A)

/-- The function is injective. -/
theorem obj_injective : Function.Injective L.obj := fun _ _ h =>
  (L.reflectPath (Path.stepChain h)).toEq

/-- The identity is an example. -/
noncomputable def identity (A : Type u) : PathReflectingFunction A where
  obj := fun a => a
  reflectPath := fun q => Path.trans q (Path.refl _)
  reflect_step := fun {_ b} q =>
    (Path.congrArg_id (Path.trans q (Path.refl b))).symm ▸ Path.Step.trans_refl_right q

/-- The action on paths with an explicit trailing identity segment. -/
noncomputable def mapPath {a b : A} (p : Path a b) : Path (L.obj a) (L.obj b) :=
  Path.trans (Path.congrArg L.obj p) (Path.refl (L.obj b))

/-- The action preserves paths with a direct `Step` witness. -/
noncomputable def mapPath_preserves_step {a b : A} (p : Path a b) :
    Path.Step (L.mapPath p) (Path.congrArg L.obj p) := by
  simpa [mapPath] using
    (Path.Step.trans_refl_right (Path.congrArg L.obj p))

/-- Preservation witness lifted to the reflexive-transitive closure. -/
theorem mapPath_preserves_rw {a b : A} (p : Path a b) :
    Rw (L.mapPath p) (Path.congrArg L.obj p) :=
  rw_of_step (L.mapPath_preserves_step p)

/-- Preservation witness lifted to rewrite equivalence. -/
noncomputable def mapPath_preserves_rweq {a b : A} (p : Path a b) :
    RwEq (L.mapPath p) (Path.congrArg L.obj p) :=
  rweq_of_step (L.mapPath_preserves_step p)

/-- Reflecting a path and then mapping it gives the path back, by explicit steps. -/
theorem map_reflect_rw {a b : A} (q : Path (L.obj a) (L.obj b)) :
    Rw (L.mapPath (L.reflectPath q)) q := by
  apply Rw.tail
  · exact rw_of_step
      (Path.Step.trans_congr_left (Path.refl (L.obj b)) (L.reflect_step q))
  · exact Path.Step.trans_refl_right q

/-- Reflection witness as rewrite equivalence. -/
noncomputable def map_reflect_rweq {a b : A} (q : Path (L.obj a) (L.obj b)) :
    RwEq (L.mapPath (L.reflectPath q)) q :=
  rweq_of_rw (L.map_reflect_rw q)

/-- Raw reflection witness exposed directly in `Step` form. -/
def reflects_path_step {a b : A} (q : Path (L.obj a) (L.obj b)) :
    Path.Step (Path.congrArg L.obj (L.reflectPath q)) q :=
  L.reflect_step q

end PathReflectingFunction

/-! ## Localizations of ordered sets -/

/-- A localization of an ordered set, seen as a category: a functor `L` with a unit `a ≤ L a` and
`L (L a) = L a`. -/
structure ReflectiveLocalization (A : Type u) [PartialOrder A] where
  obj : A → A
  monotone_obj : Monotone obj
  unit : ∀ a, a ≤ obj a
  idempotentPath : ∀ a, Path (obj (obj a)) (obj a)

namespace ReflectiveLocalization

variable {A : Type u} [PartialOrder A] (L : ReflectiveLocalization A)

/-- The arrow from `a` to `b` is inverted by the localization. -/
def Inverted (a b : A) : Prop := a ≤ b ∧ L.obj a = L.obj b

/-- The units are inverted. -/
theorem inverted_unit (a : A) : L.Inverted a (L.obj a) :=
  ⟨L.unit a, (L.idempotentPath a).toEq.symm⟩

/-- Arrows into a local object correspond to arrows out of the localization. -/
theorem le_obj_iff (a b : A) : a ≤ L.obj b ↔ L.obj a ≤ L.obj b :=
  ⟨fun h => (L.monotone_obj h).trans (L.idempotentPath b).toEq.le, fun h => (L.unit a).trans h⟩

/-- The universal property: a function that identifies the ends of all inverted arrows factors
through the localization. -/
noncomputable def factorPath {B : Type v} (g : A → B) (hg : ∀ a b, L.Inverted a b → g a = g b)
    (a : A) : Path (g a) (g (L.obj a)) :=
  Path.stepChain (hg _ _ (L.inverted_unit a))

/-- If the localization inverts an arrow between two different objects, its function isn't that
of a `PathReflectingFunction`. -/
theorem not_pathReflectingFunction {a b : A} (h : L.Inverted a b) (hab : a ≠ b) :
    ¬ ∃ F : PathReflectingFunction A, F.obj = L.obj := by
  rintro ⟨F, hF⟩
  exact hab (F.obj_injective (by rw [hF, h.2]))

end ReflectiveLocalization

/-! ## Subgroups -/

section Saturation

variable (G : Type u) [AddCommGroup G]

/-- The localization of the subgroups of `G` at the powers of `n`: the elements `x` such that
`nᵏ x` is in the subgroup for some `k`. -/
noncomputable def saturation (n : Nat) : ReflectiveLocalization (AddSubgroup G) where
  obj := fun S =>
    { carrier := {x | ∃ k, n ^ k • x ∈ S}
      zero_mem' := ⟨0, by rw [smul_zero]; exact S.zero_mem⟩
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        rw [smul_add]
        refine S.add_mem ?_ ?_
        · rw [pow_add, mul_comm, mul_smul]
          exact S.nsmul_mem hk _
        · rw [pow_add, mul_smul]
          exact S.nsmul_mem hl _
      neg_mem' := by
        rintro x ⟨k, hk⟩
        exact ⟨k, by rw [smul_neg]; exact S.neg_mem hk⟩ }
  monotone_obj := fun _ _ h _ ⟨k, hk⟩ => ⟨k, h hk⟩
  unit := fun _ _ hx => ⟨0, by rwa [pow_zero, one_smul]⟩
  idempotentPath := fun S => Path.stepChain (le_antisymm
    (by
      rintro x ⟨k, l, h⟩
      exact ⟨l + k, by rwa [pow_add, mul_smul]⟩)
    (fun x hx => ⟨0, by
      have h : n ^ 0 • x = x := by rw [pow_zero, one_smul]
      exact h.symm ▸ hx⟩))

/-- At the powers of 2, the multiples of 4 have the localization `ℤ`. -/
theorem saturation_four : (saturation Int 2).Inverted (AddSubgroup.zmultiples 4) ⊤ := by
  refine ⟨le_top, le_antisymm ((saturation Int 2).monotone_obj le_top) ?_⟩
  intro x _
  refine ⟨2, AddSubgroup.mem_zmultiples_iff.2 ⟨x, ?_⟩⟩
  rw [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The multiples of 3 don't have the localization `ℤ`, since no power of 2 is one of them. -/
theorem saturation_three : ¬ (saturation Int 2).Inverted (AddSubgroup.zmultiples 3) ⊤ := by
  rintro ⟨_, h⟩
  have h1 : (1 : Int) ∈ (saturation Int 2).obj (AddSubgroup.zmultiples 3) := by
    rw [h]
    exact (saturation Int 2).unit ⊤ trivial
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
  rw [smul_eq_mul, nsmul_eq_mul, mul_one] at hm
  have h2 : ∀ k : Nat, (2 ^ k) % 3 ≠ 0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  have h3 := h2 k
  omega

/-- So the function of this localization isn't that of a `PathReflectingFunction`. -/
theorem saturation_not_pathReflectingFunction :
    ¬ ∃ F : PathReflectingFunction (AddSubgroup Int), F.obj = (saturation Int 2).obj := by
  refine (saturation Int 2).not_pathReflectingFunction saturation_four fun h => ?_
  have h1 : (1 : Int) ∈ AddSubgroup.zmultiples (4 : Int) := h ▸ AddSubgroup.mem_top 1
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  rw [smul_eq_mul] at hm
  omega

end Saturation

/-! ## Former names -/

@[deprecated PathReflectingFunction (since := "2026-12-23"), reducible]
alias LocalizationFunctor := PathReflectingFunction
@[deprecated PathReflectingFunction.identity (since := "2026-12-23"), reducible]
alias LocalizationFunctor.identity := PathReflectingFunction.identity
@[deprecated PathReflectingFunction.mapPath (since := "2026-12-23"), reducible]
alias LocalizationFunctor.mapPath := PathReflectingFunction.mapPath
@[deprecated PathReflectingFunction.mapPath_preserves_rw (since := "2026-12-23")]
alias LocalizationFunctor.mapPath_preserves_rw := PathReflectingFunction.mapPath_preserves_rw
@[deprecated PathReflectingFunction.mapPath_preserves_rweq (since := "2026-12-23"), reducible]
alias LocalizationFunctor.mapPath_preserves_rweq := PathReflectingFunction.mapPath_preserves_rweq
@[deprecated PathReflectingFunction.mapPath_preserves_step (since := "2026-12-23"), reducible]
alias LocalizationFunctor.mapPath_preserves_step := PathReflectingFunction.mapPath_preserves_step
@[deprecated PathReflectingFunction.map_reflect_rw (since := "2026-12-23")]
alias LocalizationFunctor.map_reflect_rw := PathReflectingFunction.map_reflect_rw
@[deprecated PathReflectingFunction.map_reflect_rweq (since := "2026-12-23"), reducible]
alias LocalizationFunctor.map_reflect_rweq := PathReflectingFunction.map_reflect_rweq
@[deprecated PathReflectingFunction.obj_injective (since := "2026-12-23")]
alias LocalizationFunctor.obj_injective := PathReflectingFunction.obj_injective
@[deprecated PathReflectingFunction.reflects_path_step (since := "2026-12-23"), reducible]
alias LocalizationFunctor.reflects_path_step := PathReflectingFunction.reflects_path_step

@[deprecated ReflectiveLocalization.not_pathReflectingFunction (since := "2026-12-23")]
alias ReflectiveLocalization.not_localizationFunctor :=
  ReflectiveLocalization.not_pathReflectingFunction

@[deprecated saturation_not_pathReflectingFunction (since := "2026-12-23")]
alias saturation_not_localizationFunctor := saturation_not_pathReflectingFunction

end Localization
end ComputationalPaths
