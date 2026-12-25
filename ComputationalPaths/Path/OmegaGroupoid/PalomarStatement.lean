/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.OmegaWeakGroupoid

/-!
# Publication boundary for the computational-path omega-groupoid

This file states, in one record, what the library proves about the derivation tower and
its RwEq-level presentation.  It was written for a Palomar submission.  The current
submission is a different one, the associativity certificate in `Challenge.lean` and
`Solution.lean`, and doesn't use this file.

The certificate has two presentations:

* the Type-valued derivation tower, in dimensions up to five, with core rewrite
  steps that decrease an explicit measure, and two normalizers: `normalizeDeriv`
  reaches a strict normal form, and `strict_normalize` also cancels neighbouring
  inverse pairs until none is left, so that no core rewrite applies to its output; and
* the RwEq-level presentation on the path operations, with the laws of a bicategory
  whose 2-cells are invertible, up to 3-cells.  It exposes cancellation, explicit
  Mac Lane pentagon and triangle routes built from the associator and the unitors,
  inverse-cancellation coherence, interchange, and Eckmann--Hilton commutativity.

`omegaGroupoidCertificate` is the certificate of a type `A`.

The route-count fields make the coherence content inspectable: the pentagon
routes use two and three primitive rewrite edges, while the triangle routes
use two and one.  So each of these 3-cells connects two different rewrite
certificates.  The 3-cells themselves are generators of the tower: the pentagon,
the triangle and the diamond fillers are constructors of `MetaStep₃`, and are not
derived from simpler laws.

What some fields do and do not say:

* `normalization_core` is the normalization statement: the output of
  `normalizeDeriv` is a strict normal form.  Such an output can still contain a
  step next to its inverse (`normalizeDeriv_not_coreIrreducible`).
* `normalization_irreducible` is about `strict_normalize`.  It can fail: with
  `normalizeDeriv` in its place it is false as soon as `A` has a point
  (`normalizeDeriv_not_coreIrreducible`).
  `normalization_reduced_word` says which word the output spells.  Neither says that
  core rewrites lead from a derivation to its normal form.
* `presentation_laws` ties the pentagon and triangle routes of `presentation_omega` to
  its associator and unitors.  Those equations can fail
  (`presentation_omega_ne_swappedPentagon`).  Its other laws ask for 3-cells.
* `presentation_is_canonical` fixes the presentation, so `presentation_laws` is a statement
  about computational paths and not about some record that satisfies them.
* Any two parallel paths are joined by a derivation, and any two parallel
  derivations by a 3-cell (`contractible_from_level_two`).  The content of the route
  fields is therefore which routes they name, which the `_eq` fields fix, and not that
  their ends can be joined.  For the same reason `presentation_bridge` and all fields
  that ask only for a 3-cell add no condition: they choose a cell.

The weak omega-groupoid in all dimensions, as an algebra for a normalized
contractible globular operad, is not part of this certificate.  It is
`OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid` in
`NativeWeakOmegaGroupoid.lean`.

The scope remains exact.  This is an extensional Lean formalization of the
computational-path construction.  It does not claim an intensional HoTT
identity type or a constructive Squier finite-derivation-type theorem.
-/

namespace ComputationalPaths
namespace Path
namespace PalomarOmegaGroupoid

universe u

/-! ## A finite syntax invariant for rewrite certificates -/

/-- Count primitive `Step` constructors in an `RwEq` certificate.

The count ignores the administrative constructors `refl`, `symm`, and
`trans`; it records only the number of primitive rewrite edges.  It is used
below to certify that the two named coherence routes have different syntax. -/
def rwEqStepCount {A : Type u} {a b : A} {p q : Path a b} : RwEq p q → Nat
  | .refl _ => 0
  | .step _ => 1
  | .symm h => rwEqStepCount h
  | .trans h₁ h₂ => rwEqStepCount h₁ + rwEqStepCount h₂

/-! ## The selected proof-relevant certificate -/

/-- The selected data and laws for the derivation tower and the RwEq-level presentation
on `A`.  The header of this file says what the fields do and do not state. -/
structure OmegaGroupoidCertificate (A : Type u) where
  /- The two repository-native packages. -/
  derivation_omega :
    _root_.ComputationalPaths.Path.OmegaGroupoid.StabilizedOmegaGroupoid A
  presentation_omega :
    _root_.ComputationalPaths.Path.OmegaGroupoid.OmegaWeakGroupoid A
  derivation_cells_are_explicit :
    derivation_omega.cells =
      _root_.ComputationalPaths.Path.OmegaGroupoid.CellType A
  derivation_cells_are_tower_cells : derivation_omega.HasTowerCells
  stabilization_is_canonical :
    derivation_omega.stabilization =
      _root_.ComputationalPaths.Path.OmegaGroupoid.stabilization_theorem A

  /- The presentation is the one of computational paths, and its associator, unitors and
  routes satisfy the laws of a bicategory with invertible 2-cells, up to 3-cells. -/
  presentation_is_canonical :
    presentation_omega =
      _root_.ComputationalPaths.Path.OmegaGroupoid.compPathOmegaWeakGroupoid A
  presentation_laws : presentation_omega.CoherenceLaws

  /- Derivations and `RwEq` certificates are the same data. -/
  presentation_bridge : ∀ {a b : A} {p q : Path a b},
    Nonempty
        (_root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q) ↔
      RwEqProp p q
  two_cell_sound : ∀ {a b : A} {p q : Path a b},
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q → RwEq p q
  two_cell_complete : ∀ {a b : A} {p q : Path a b},
    RwEq p q → _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q
  two_cell_sound_eq : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    two_cell_sound d = _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.toRwEq d
  two_cell_complete_eq : ∀ {a b : A} {p q : Path a b} (h : RwEq p q),
    two_cell_complete h = _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.ofRwEq h
  two_cell_to_rw_eq_roundtrip : ∀ {a b : A} {p q : Path a b}
    (h : RwEq p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.toRwEq
      (_root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.ofRwEq h) = h
  two_cell_reification_roundtrip : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.ofRwEq
        (_root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.toRwEq d) = d

  /- Normalization.  `normalizeDeriv` gives a strict normal form.  `strict_normalize`
  gives a derivation that spells the reduced word and to which no core rewrite applies.
  Core steps decrease a measure, and a 3-cell joins each derivation to both normal
  forms. -/
  normalization_core : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.StrictNormalForm
        (_root_.ComputationalPaths.Path.OmegaGroupoid.normalizeDeriv d) ∧
      0 < _root_.ComputationalPaths.Path.OmegaGroupoid.kboWeight d
  normalization_irreducible : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.CoreIrreducible
      (_root_.ComputationalPaths.Path.OmegaGroupoid.strict_normalize d)
  normalization_reduced_word : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.flatten
        (_root_.ComputationalPaths.Path.OmegaGroupoid.strict_normalize d) =
      _root_.ComputationalPaths.Path.OmegaGroupoid.reduce_signed
        (_root_.ComputationalPaths.Path.OmegaGroupoid.flatten d)
  core_step_decreases : ∀ {a b : A} {p q : Path a b}
    {d₁ d₂ : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q},
    _root_.ComputationalPaths.Path.OmegaGroupoid.CoreStep d₁ d₂ →
      (_root_.ComputationalPaths.Path.OmegaGroupoid.kboWeight d₂ <
          _root_.ComputationalPaths.Path.OmegaGroupoid.kboWeight d₁) ∨
        (_root_.ComputationalPaths.Path.OmegaGroupoid.kboWeight d₂ =
            _root_.ComputationalPaths.Path.OmegaGroupoid.kboWeight d₁ ∧
          _root_.ComputationalPaths.Path.OmegaGroupoid.redexCount d₂ <
            _root_.ComputationalPaths.Path.OmegaGroupoid.redexCount d₁)
  normalization_bridge : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₃ d
      (_root_.ComputationalPaths.Path.OmegaGroupoid.normalizeDeriv d)
  strict_normalization_bridge : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₃ d
      (_root_.ComputationalPaths.Path.OmegaGroupoid.strict_normalize d)

  /- Explicit pentagon routes and a 3-cell between them. -/
  pentagon_right_route : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    RwEq
      (Path.trans (Path.trans (Path.trans f g) h) k)
      (Path.trans f (Path.trans g (Path.trans h k)))
  pentagon_left_route : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    RwEq
      (Path.trans (Path.trans (Path.trans f g) h) k)
      (Path.trans f (Path.trans g (Path.trans h k)))
  pentagon_right_route_eq : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    pentagon_right_route f g h k =
      RwEq.trans (RwEq.step (Step.trans_assoc (Path.trans f g) h k))
        (RwEq.step (Step.trans_assoc f g (Path.trans h k)))
  pentagon_left_route_eq : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    pentagon_left_route f g h k =
      RwEq.trans
        (RwEq.trans (RwEq.step (Step.trans_congr_left k (Step.trans_assoc f g h)))
          (RwEq.step (Step.trans_assoc f (Path.trans g h) k)))
        (RwEq.step (Step.trans_congr_right f (Step.trans_assoc g h k)))
  pentagon_route_step_counts : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    rwEqStepCount (pentagon_right_route f g h k) = 2 ∧
      rwEqStepCount (pentagon_left_route f g h k) = 3
  pentagon_routes_distinct : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    pentagon_right_route f g h k ≠ pentagon_left_route f g h k
  pentagon_coherence : ∀ {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    _root_.ComputationalPaths.Path.OmegaGroupoid.RwEq₃
      (pentagon_right_route f g h k) (pentagon_left_route f g h k)

  /- Explicit triangle routes and a 3-cell between them. -/
  triangle_left_route : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    RwEq
      (Path.trans (Path.trans f (Path.refl b)) g)
      (Path.trans f g)
  triangle_right_route : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    RwEq
      (Path.trans (Path.trans f (Path.refl b)) g)
      (Path.trans f g)
  triangle_left_route_eq : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    triangle_left_route f g =
      RwEq.trans (RwEq.step (Step.trans_assoc f (Path.refl b) g))
        (RwEq.step (Step.trans_congr_right f (Step.trans_refl_left g)))
  triangle_right_route_eq : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    triangle_right_route f g =
      RwEq.step (Step.trans_congr_left g (Step.trans_refl_right f))
  triangle_route_step_counts : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    rwEqStepCount (triangle_left_route f g) = 2 ∧
      rwEqStepCount (triangle_right_route f g) = 1
  triangle_routes_distinct : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    triangle_left_route f g ≠ triangle_right_route f g
  triangle_coherence : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    _root_.ComputationalPaths.Path.OmegaGroupoid.RwEq₃
      (triangle_left_route f g) (triangle_right_route f g)

  /- A second critical-pair family and the 2-loop consequence. -/
  inverse_route_assoc_then_cancel : ∀ {a b : A} (p : Path a b),
    RwEq (Path.trans (Path.trans p (Path.symm p)) p) p
  inverse_route_cancel_then_unit : ∀ {a b : A} (p : Path a b),
    RwEq (Path.trans (Path.trans p (Path.symm p)) p) p
  inverse_route_assoc_then_cancel_eq : ∀ {a b : A} (p : Path a b),
    inverse_route_assoc_then_cancel p =
      RwEq.trans (RwEq.step (Step.trans_assoc p (Path.symm p) p))
        (RwEq.step (Step.trans_cancel_left p p))
  inverse_route_cancel_then_unit_eq : ∀ {a b : A} (p : Path a b),
    inverse_route_cancel_then_unit p =
      RwEq.trans (RwEq.step (Step.trans_congr_left p (Step.trans_symm p)))
        (RwEq.step (Step.trans_refl_left p))
  inverse_coherence : ∀ {a b : A} (p : Path a b),
    _root_.ComputationalPaths.Path.OmegaGroupoid.RwEq₃
      (inverse_route_assoc_then_cancel p)
      (inverse_route_cancel_then_unit p)
  interchange_coherence : ∀ {a b c : A}
    {p p' p'' : Path a b} {q q' q'' : Path b c}
    (α : RwEq p p') (β : RwEq p' p'')
    (γ : RwEq q q') (δ : RwEq q' q''),
    _root_.ComputationalPaths.Path.OmegaGroupoid.RwEq₃
      (_root_.ComputationalPaths.EckmannHilton.hcomp
        (_root_.ComputationalPaths.EckmannHilton.vcomp α β)
        (_root_.ComputationalPaths.EckmannHilton.vcomp γ δ))
      (_root_.ComputationalPaths.EckmannHilton.vcomp
        (_root_.ComputationalPaths.EckmannHilton.hcomp α γ)
        (_root_.ComputationalPaths.EckmannHilton.hcomp β δ))
  eckmann_hilton : ∀ {a : A}
    (α β : _root_.ComputationalPaths.EckmannHilton.TwoLoop A a),
    _root_.ComputationalPaths.Path.OmegaGroupoid.RwEq₃
      (_root_.ComputationalPaths.EckmannHilton.vcomp α β)
      (_root_.ComputationalPaths.EckmannHilton.vcomp β α)

  /- Explicitly record where syntax remains nontrivial. -/
  path_trace_nontrivial : ∀ (a : A),
    Path.ofEq (rfl : a = a) ≠ Path.refl a
  two_cell_syntax_nontrivial : ∀ {a b : A} (p : Path a b),
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.refl p ≠
      _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂.vcomp
        (.refl p) (.refl p)
  three_cell_syntax_nontrivial : ∀ {a b : A} {p q : Path a b}
    (d : _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₂ p q),
    _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₃.refl d ≠
      _root_.ComputationalPaths.Path.OmegaGroupoid.Derivation₃.step
        (_root_.ComputationalPaths.Path.OmegaGroupoid.MetaStep₃.rweq_transport
          (d₁ := d) (d₂ := d) rfl)

/-! ## The certificate of a type -/

open ComputationalPaths.Path.OmegaGroupoid

/-- The certificate of a type `A`, assembled from the results of the library. -/
noncomputable def omegaGroupoidCertificate (A : Type u) : OmegaGroupoidCertificate A where
  derivation_omega := compPathStabilizedOmegaGroupoid A
  presentation_omega := compPathOmegaWeakGroupoid A
  derivation_cells_are_explicit := rfl
  derivation_cells_are_tower_cells := compPathStabilizedOmegaGroupoid_hasTowerCells A
  stabilization_is_canonical := rfl
  presentation_is_canonical := rfl
  presentation_laws := compPathCoherenceLaws A
  presentation_bridge :=
    ⟨fun ⟨d⟩ => ⟨d.toRwEq⟩, fun ⟨h⟩ => ⟨Derivation₂.ofRwEq h⟩⟩
  two_cell_sound := Derivation₂.toRwEq
  two_cell_complete := Derivation₂.ofRwEq
  two_cell_sound_eq _ := rfl
  two_cell_complete_eq _ := rfl
  two_cell_to_rw_eq_roundtrip := Derivation₂.toRwEq_ofRwEq
  two_cell_reification_roundtrip := Derivation₂.ofRwEq_toRwEq
  normalization_core d := ⟨normalizeDeriv_is_strict d, kboWeight_pos d⟩
  normalization_irreducible := strict_normalize_coreIrreducible
  normalization_reduced_word d := (strict_normalize_spec d).1
  core_step_decreases := OmegaGroupoid.core_step_decreases
  normalization_bridge := to_normal_form₃
  strict_normalization_bridge d := contractibility₃ d (strict_normalize d)
  pentagon_right_route := OmegaGroupoidCompPaths.pentagon_right_route
  pentagon_left_route := OmegaGroupoidCompPaths.pentagon_left_route
  pentagon_right_route_eq _ _ _ _ := rfl
  pentagon_left_route_eq _ _ _ _ := rfl
  pentagon_route_step_counts _ _ _ _ := ⟨rfl, rfl⟩
  pentagon_routes_distinct _ _ _ _ h :=
    absurd (_root_.congrArg rwEqStepCount h) (show ¬ ((2 : Nat) = 3) by decide)
  pentagon_coherence := OmegaGroupoidCompPaths.pentagon_coherence
  triangle_left_route := OmegaGroupoidCompPaths.triangle_left_route
  triangle_right_route := OmegaGroupoidCompPaths.triangle_right_route
  triangle_left_route_eq _ _ := rfl
  triangle_right_route_eq _ _ := rfl
  triangle_route_step_counts _ _ := ⟨rfl, rfl⟩
  triangle_routes_distinct _ _ h :=
    absurd (_root_.congrArg rwEqStepCount h) (show ¬ ((2 : Nat) = 1) by decide)
  triangle_coherence := OmegaGroupoidCompPaths.triangle_coherence
  inverse_route_assoc_then_cancel := OmegaGroupoidCompPaths.inverse_route_assoc_then_cancel
  inverse_route_cancel_then_unit := OmegaGroupoidCompPaths.inverse_route_cancel_then_unit
  inverse_route_assoc_then_cancel_eq _ := rfl
  inverse_route_cancel_then_unit_eq _ := rfl
  inverse_coherence := OmegaGroupoidCompPaths.inverse_coherence
  interchange_coherence := EckmannHilton.interchange
  eckmann_hilton := EckmannHilton.eckmann_hilton
  path_trace_nontrivial a h := by
    have hs := _root_.congrArg (fun r : Path a a => r.steps) h
    simp [Path.ofEq, Path.refl] at hs
  two_cell_syntax_nontrivial _ h := by cases h
  three_cell_syntax_nontrivial _ h := by cases h

/-! ## Data that the certificate rejects -/

/-- On an inhabited type no certificate has the presentation whose two pentagon routes are
both the long one, although that presentation is an `OmegaWeakGroupoid`. -/
theorem presentation_omega_ne_swappedPentagon {A : Type u} (a : A)
    (C : OmegaGroupoidCertificate A) :
    C.presentation_omega ≠ swappedPentagon A := by
  intro h
  exact swappedPentagon_no_coherenceLaws A a (h ▸ C.presentation_laws)

/-- No certificate has a derivation tower whose underlying record has constant cells. -/
theorem weak_omega_ne_withConstantCells {A : Type u} (C : OmegaGroupoidCertificate A) :
    C.derivation_omega.weak_omega ≠ WeakOmegaGroupoid.withConstantCells A := by
  intro h
  exact WeakOmegaGroupoid.withConstantCells_not_hasTowerCells A
    (h ▸ C.derivation_cells_are_tower_cells.weak_cells_eq)

/-- The irreducibility field is false for `normalizeDeriv`: at every path there is a
derivation whose `normalizeDeriv` still has a core rewrite. -/
theorem normalization_irreducible_fails_for_normalizeDeriv {A : Type u} {a b : A}
    (p : Path a b) :
    ¬ ∀ {p q : Path a b} (d : Derivation₂ p q), CoreIrreducible (normalizeDeriv d) := by
  intro h
  obtain ⟨d, hd⟩ := normalizeDeriv_not_coreIrreducible p
  exact hd (h d)

end PalomarOmegaGroupoid
end Path
end ComputationalPaths
