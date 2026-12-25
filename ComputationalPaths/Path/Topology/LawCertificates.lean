/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Topology Law Certificates

Shared certificate records for topology modules that replace bare `True`
placeholders with concrete computational-path evidence.
-/

namespace ComputationalPaths
namespace Path
namespace Topology

universe u

/-- A compact certificate that a domain law has been anchored to concrete
left/right data and carries computational path evidence for the law witness.
The evidence is the `witness`: a certificate exists exactly when `lhs = rhs`
(`PathLawCertificate.nonempty_iff`). -/
structure PathLawCertificate {α : Type u} (lhs rhs : α) where
  witness : Path lhs rhs
  rightUnit : RwEq (Path.trans witness (Path.refl rhs)) witness
  inverseCancel : RwEq (Path.trans witness (Path.symm witness)) (Path.refl lhs)

namespace PathLawCertificate

/-- Build a law certificate from an explicit computational path. -/
noncomputable def ofPath {α : Type u} {lhs rhs : α} (p : Path lhs rhs) :
    PathLawCertificate lhs rhs where
  witness := p
  rightUnit := rweq_cmpA_refl_right p
  inverseCancel := rweq_cmpA_inv_right p

/-- Reflexive law certificate at a concrete anchor. -/
noncomputable def refl {α : Type u} (x : α) : PathLawCertificate x x :=
  ofPath (Path.refl x)

/-! ## What a certificate shows

The two `RwEq` fields hold for every path, so a certificate carries exactly the
equality of its two sides. -/

/-- A certificate exists exactly when the two sides are equal. -/
theorem nonempty_iff {α : Type u} (lhs rhs : α) :
    Nonempty (PathLawCertificate lhs rhs) ↔ lhs = rhs :=
  ⟨fun ⟨c⟩ => c.witness.toEq, fun h => ⟨ofPath (Path.ofEq h)⟩⟩

/-- There is no certificate for a false law, such as `0 = 1`. -/
theorem not_nonempty_zero_one : ¬ Nonempty (PathLawCertificate (0 : Nat) 1) := by
  rw [nonempty_iff]
  decide

/-- A certificate is determined by its witness and its two rewrites, and the
witness is not unique: two certificates of the same law can have different
witnesses. -/
theorem exists_witness_ne {α : Type u} (x : α) :
    ∃ c c' : PathLawCertificate x x, c.witness ≠ c'.witness :=
  ⟨refl x, ofPath (Path.ofEq rfl), refl_ne_ofEq x⟩

end PathLawCertificate

end Topology
end Path
end ComputationalPaths
