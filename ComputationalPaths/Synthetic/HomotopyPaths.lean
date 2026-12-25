/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# HoTT-style names for path operations

`concat`, `inverse`, `ap`, `apd` and pointwise `Homotopy` are computational path
operations under other names, with `Path.Step` rules and `RwEq` witnesses for
several of their laws.

As equalities of raw paths, `hTrans_assoc`, the unit laws and
`whiskerRight_hTrans` hold, while `hTrans_hSymm_iff` shows that a homotopy
cancels with its inverse only when it has no steps.
-/

namespace ComputationalPaths
namespace Synthetic

open Path

universe u v

section PathOperations

variable {A : Type u}

/-- HoTT-style path concatenation. -/
@[simp] noncomputable abbrev concat {a b c : A} (p : Path a b) (q : Path b c) : Path a c :=
  Path.trans p q

/-- HoTT-style inverse of a path. -/
@[simp] noncomputable abbrev inverse {a b : A} (p : Path a b) : Path b a :=
  Path.symm p

/-- HoTT-style action on paths (`ap`). -/
@[simp] noncomputable abbrev ap {B : Type v} (f : A → B) {x y : A}
    (p : Path x y) : Path (f x) (f y) :=
  Path.congrArg f p

/-- One step removes a reflexive path on the left. -/
noncomputable def concat_left_unit_step {a b : A} (p : Path a b) :
    Path.Step (concat (Path.refl a) p) p := by
  simpa [concat] using (Path.Step.trans_refl_left p)

/-- One step removes a reflexive path on the right. -/
noncomputable def concat_right_unit_step {a b : A} (p : Path a b) :
    Path.Step (concat p (Path.refl b)) p := by
  simpa [concat] using (Path.Step.trans_refl_right p)

/-- One step moves the brackets of a composite of three paths. -/
noncomputable def concat_assoc_step {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.Step (concat (concat p q) r) (concat p (concat q r)) := by
  simpa [concat] using (Path.Step.trans_assoc p q r)

/-- One step cancels a path with its inverse on the right. -/
noncomputable def concat_inverse_right_step {a b : A} (p : Path a b) :
    Path.Step (concat p (inverse p)) (Path.refl a) := by
  simpa [concat, inverse] using (Path.Step.trans_symm p)

/-- One step cancels a path with its inverse on the left. -/
noncomputable def concat_inverse_left_step {a b : A} (p : Path a b) :
    Path.Step (concat (inverse p) p) (Path.refl b) := by
  simpa [concat, inverse] using (Path.Step.symm_trans p)

/-- One step turns the inverse of a composite into the composite of the inverses. -/
noncomputable def inverse_concat_step {a b c : A}
    (p : Path a b) (q : Path b c) :
    Path.Step (inverse (concat p q)) (concat (inverse q) (inverse p)) := by
  simpa [concat, inverse] using (Path.Step.symm_trans_congr p q)

/-- The reflexive path is a left unit. -/
noncomputable def concat_left_unit_rweq {a b : A} (p : Path a b) :
    RwEq (concat (Path.refl a) p) p :=
  rweq_of_step (concat_left_unit_step p)

/-- The reflexive path is a right unit. -/
noncomputable def concat_right_unit_rweq {a b : A} (p : Path a b) :
    RwEq (concat p (Path.refl b)) p :=
  rweq_of_step (concat_right_unit_step p)

/-- Composition is associative. -/
noncomputable def concat_assoc_rweq {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (concat (concat p q) r) (concat p (concat q r)) :=
  rweq_of_step (concat_assoc_step p q r)

/-- The inverse is a right inverse. -/
noncomputable def concat_inverse_right_rweq {a b : A} (p : Path a b) :
    RwEq (concat p (inverse p)) (Path.refl a) :=
  rweq_of_step (concat_inverse_right_step p)

/-- The inverse is a left inverse. -/
noncomputable def concat_inverse_left_rweq {a b : A} (p : Path a b) :
    RwEq (concat (inverse p) p) (Path.refl b) :=
  rweq_of_step (concat_inverse_left_step p)

end PathOperations

section DependentOperations

variable {A : Type u} {P : A → Type u}

/-- HoTT-style dependent action on paths (`apd`). -/
@[simp] noncomputable abbrev apd (f : (x : A) → P x) {a b : A} (p : Path a b) :
    Path (Path.transport (A := A) (D := P) p (f a)) (f b) :=
  Path.apd (A := A) (B := P) f p

/-- Canonical path witnessing that transport along `refl` computes to identity. -/
noncomputable def transportReflPath {a : A} (u : P a) :
    Path (Path.transport (A := A) (D := P) (Path.refl a) u) u :=
  Path.stepChain (A := P a)
    (a := Path.transport (A := A) (D := P) (Path.refl a) u)
    (b := u)
    (Path.transport_refl (A := A) (D := P) (a := a) (x := u))

/-- One step reduces a dependent function on the reflexive path to the reflexive path. -/
noncomputable def apd_refl_step (f : (x : A) → P x) (a : A) :
    Path.Step (apd (A := A) (P := P) f (Path.refl a)) (Path.refl (f a)) := by
  simpa [apd] using (Path.Step.apd_refl (A := A) (B := P) f a)

/-- One step reduces the path for transport along the reflexive path to the reflexive path. -/
noncomputable def transport_refl_step {a : A} (u : P a) :
    Path.Step (transportReflPath (A := A) (P := P) u) (Path.refl u) := by
  simpa [transportReflPath] using
    (Path.Step.transport_refl_beta (A := A) (B := P) (a := a) u)

/-- A dependent function sends the reflexive path to the reflexive path. -/
noncomputable def apd_refl_rweq (f : (x : A) → P x) (a : A) :
    RwEq (apd (A := A) (P := P) f (Path.refl a)) (Path.refl (f a)) :=
  rweq_of_step (apd_refl_step (A := A) (P := P) f a)

/-- The path for transport along the reflexive path is trivial. -/
noncomputable def transport_refl_rweq {a : A} (u : P a) :
    RwEq (transportReflPath (A := A) (P := P) u) (Path.refl u) :=
  rweq_of_step (transport_refl_step (A := A) (P := P) u)

end DependentOperations

section HomotopyOperations

variable {A : Type u} {B : Type u} {C : Type u}

/-- HoTT-style homotopies between non-dependent maps. -/
abbrev Homotopy {X : Type u} {Y : Type u} (f g : X → Y) : Type u :=
  (x : X) → Path (f x) (g x)

/-- The reflexive homotopy. -/
@[simp] noncomputable def hRefl (f : A → B) : Homotopy f f :=
  fun x => Path.refl (f x)

/-- The inverse of a homotopy. -/
@[simp] noncomputable def hSymm {f g : A → B} (H : Homotopy f g) : Homotopy g f :=
  fun x => inverse (H x)

/-- The composite of two homotopies. -/
@[simp] noncomputable def hTrans {f g h : A → B}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) : Homotopy f h :=
  fun x => concat (H₁ x) (H₂ x)

/-- Apply a function after a homotopy. -/
@[simp] noncomputable def whiskerRight (k : B → C) {f g : A → B}
    (H : Homotopy f g) : Homotopy (fun x => k (f x)) (fun x => k (g x)) :=
  fun x => ap (A := B) k (H x)

/-- Apply a homotopy after a function. -/
@[simp] noncomputable def whiskerLeft {X : Type u} (h : X → A) {f g : A → B}
    (H : Homotopy f g) : Homotopy (fun x => f (h x)) (fun x => g (h x)) :=
  fun x => H (h x)

/-- One step removes the reflexive homotopy on the left, at each point. -/
noncomputable def hTrans_left_unit_step {f g : A → B} (H : Homotopy f g) (x : A) :
    Path.Step (hTrans (hRefl f) H x) (H x) := by
  simpa [hTrans, hRefl, concat] using (Path.Step.trans_refl_left (H x))

/-- One step removes the reflexive homotopy on the right, at each point. -/
noncomputable def hTrans_right_unit_step {f g : A → B} (H : Homotopy f g) (x : A) :
    Path.Step (hTrans H (hRefl g) x) (H x) := by
  simpa [hTrans, hRefl, concat] using (Path.Step.trans_refl_right (H x))

/-- One step moves the brackets of a composite of three homotopies, at each point. -/
noncomputable def hTrans_assoc_step {f g h k : A → B}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) (H₃ : Homotopy h k) (x : A) :
    Path.Step (hTrans (hTrans H₁ H₂) H₃ x) (hTrans H₁ (hTrans H₂ H₃) x) := by
  simpa [hTrans, concat] using (Path.Step.trans_assoc (H₁ x) (H₂ x) (H₃ x))

/-- One step reduces the path from function extensionality, applied at `x`, to the homotopy at `x`.
-/
noncomputable def homotopy_app_step {f g : A → B} (H : Homotopy f g) (x : A) :
    Path.Step
      (Path.congrArg (fun k : A → B => k x)
        (Path.lamCongr (f := f) (g := g) H))
      (H x) := by
  simpa [Homotopy] using (Path.Step.fun_app_beta (A := B) (f := f) (g := g) H x)

/-- Composition of homotopies is associative at each point. -/
noncomputable def hTrans_assoc_rweq {f g h k : A → B}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) (H₃ : Homotopy h k) (x : A) :
    RwEq (hTrans (hTrans H₁ H₂) H₃ x) (hTrans H₁ (hTrans H₂ H₃) x) :=
  rweq_of_step (hTrans_assoc_step H₁ H₂ H₃ x)

/-- The path from function extensionality, applied at `x`, reduces to the homotopy at `x`. -/
noncomputable def homotopy_app_rweq {f g : A → B} (H : Homotopy f g) (x : A) :
    RwEq
      (Path.congrArg (fun k : A → B => k x)
        (Path.lamCongr (f := f) (g := g) H))
      (H x) :=
  rweq_of_step (homotopy_app_step H x)

end HomotopyOperations

section RawHomotopies

variable {A B C : Type u}

theorem hTrans_assoc {f g h k : A → B}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) (H₃ : Homotopy h k) :
    hTrans (hTrans H₁ H₂) H₃ = hTrans H₁ (hTrans H₂ H₃) :=
  funext fun x => Path.trans_assoc (H₁ x) (H₂ x) (H₃ x)

theorem hTrans_left_unit {f g : A → B} (H : Homotopy f g) : hTrans (hRefl f) H = H :=
  funext fun x => Path.trans_refl_left (H x)

theorem hTrans_right_unit {f g : A → B} (H : Homotopy f g) : hTrans H (hRefl g) = H :=
  funext fun x => Path.trans_refl_right (H x)

/-- A homotopy cancels with its inverse exactly if it has no steps. -/
theorem hTrans_hSymm_iff {f g : A → B} (H : Homotopy f g) :
    hTrans H (hSymm H) = hRefl f ↔ ∀ x, (H x).steps = [] := by
  constructor
  · intro h x
    have h' := _root_.congrArg (fun K : Homotopy f f => (K x).steps.length) h
    simp only [hTrans, hSymm, hRefl, Path.trans, Path.symm, Path.refl, List.length_append,
      List.length_map, List.length_reverse, List.length_nil] at h'
    exact List.eq_nil_of_length_eq_zero (by omega)
  · intro h
    funext x
    have hx := h x
    show Path.trans (H x) (Path.symm (H x)) = Path.refl (f x)
    simp only [Path.trans, Path.symm, Path.refl, hx]
    rfl

/-- The homotopy with one step at each point doesn't cancel with its inverse. -/
theorem one_step_not_cancel (f : A → B) (a : A) :
    hTrans (fun x => Path.stepChain (rfl : f x = f x))
      (hSymm fun x => Path.stepChain (rfl : f x = f x)) ≠ hRefl f := fun h =>
  List.cons_ne_nil _ _ ((hTrans_hSymm_iff _).1 h a)

/-- Whiskering with a function respects composition of homotopies. -/
theorem whiskerRight_hTrans (k : B → C) {f g h : A → B}
    (H₁ : Homotopy f g) (H₂ : Homotopy g h) :
    whiskerRight k (hTrans H₁ H₂) = hTrans (whiskerRight k H₁) (whiskerRight k H₂) :=
  funext fun x => Path.congrArg_trans k (H₁ x) (H₂ x)

end RawHomotopies

end Synthetic
end ComputationalPaths
