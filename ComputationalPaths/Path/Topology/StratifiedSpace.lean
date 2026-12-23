/-
# StratifiedSpace

Stratified spaces via computational paths.

This public module surfaces representative constructions from
`StratifiedSpaceDeep` under the
`ComputationalPaths.Path.Topology.StratifiedSpace` namespace so the public
topology layer exposes discoverable entry points instead of only the deep file.

These are chains of rewrite rules between terms.  The rules are assumed, not proved
from a definition of a stratified space, and most of them are weaker than equality.
A path between links only says that the two spaces are built from the same link, and
one between perversities or strata only that they are comparable.  The `_length`
theorems count the steps of a chain and say nothing about spaces.  What the rules keep
apart is in the last section.
-/

import ComputationalPaths.Path.Topology.StratifiedSpaceDeep
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths.Path.Topology.StratifiedSpace

open ComputationalPaths

/-! ## Representative stratified-space traces -/

/-- A stratum and the bottom stratum are related by the frontier rule. -/
@[inline] noncomputable def frontier_to_bottom (n : Nat) :=
  ComputationalPaths.StratPath.frontier_to_bottom n

theorem frontier_to_bottom_length (n : Nat) :
    ComputationalPaths.StratPath.length (frontier_to_bottom n) = 1 := rfl

/-- Two uses of the frontier rules. -/
@[inline] noncomputable def frontier_chain_two (n : Nat) :=
  ComputationalPaths.StratPath.frontier_chain_two n

theorem frontier_chain_two_length (n : Nat) :
    ComputationalPaths.StratPath.length (frontier_chain_two n) = 2 := rfl

/-- Two rules between spaces built from one link. -/
@[inline] noncomputable def link_cone_product_chain (l : ComputationalPaths.LinkType) :=
  ComputationalPaths.StratPath.link_cone_product_chain l

theorem link_cone_product_chain_length (l : ComputationalPaths.LinkType) :
    ComputationalPaths.StratPath.length (link_cone_product_chain l) = 2 := rfl

/-- The zero and the top perversity are comparable, by way of the middle one.  They are not equal. -/
@[inline] noncomputable def perv_full_chain :=
  ComputationalPaths.StratPath.perv_full_chain

theorem perv_full_chain_length :
    ComputationalPaths.StratPath.length perv_full_chain = 2 := rfl

/-- The commutativity rule for direct sums, used twice. -/
@[inline] noncomputable def ih_direct_sum_double_comm
    (a b : ComputationalPaths.IHGroup) :=
  ComputationalPaths.StratPath.ih_direct_sum_double_comm a b

theorem ih_direct_sum_double_comm_length
    (a b : ComputationalPaths.IHGroup) :
    ComputationalPaths.StratPath.length (ih_direct_sum_double_comm a b) = 2 := rfl

/-- Three rules on the truncation at 0 of a stalk term.  No sheaf is defined. -/
@[inline] noncomputable def ic_double_norm
    (s : ComputationalPaths.ICSheafStalk) :=
  ComputationalPaths.StratPath.ic_double_norm s

theorem ic_double_norm_length
    (s : ComputationalPaths.ICSheafStalk) :
    ComputationalPaths.StratPath.length (ic_double_norm s) = 3 := rfl

/-- The rule that relates the two halves of a t-structure, forwards and backwards.  It is not an
equality of the halves. -/
@[inline] noncomputable def bbd_t_roundtrip :=
  ComputationalPaths.StratPath.bbd_t_roundtrip

theorem bbd_t_roundtrip_length :
    ComputationalPaths.StratPath.length bbd_t_roundtrip = 2 := rfl

/-- The terms for a regular point and for a critical point with indices 0 and 0 are related by the
rules for Morse data.  No function or space is involved. -/
@[inline] noncomputable def morse_regular_to_symm :=
  ComputationalPaths.StratPath.morse_regular_to_symm

theorem morse_regular_to_symm_length :
    ComputationalPaths.StratPath.length morse_regular_to_symm = 3 := rfl

/-- Two rules for exit paths. -/
@[inline] noncomputable def exit_id_then_compose
    (a b c : ComputationalPaths.StratumIdx) :=
  ComputationalPaths.StratPath.exit_id_then_compose a b c

theorem exit_id_then_compose_length
    (a b c : ComputationalPaths.StratumIdx) :
    ComputationalPaths.StratPath.length (exit_id_then_compose a b c) = 2 := rfl

/-- The terms for a link and for its product with a sphere of dimension 0 are related by two rules.
It says that both are built from the same link.  It is not a structure theorem for stratified
spaces, and the two spaces are not homeomorphic in general. -/
@[inline] noncomputable def stratified_structure_thm
    (l : ComputationalPaths.LinkType) :=
  ComputationalPaths.StratPath.stratified_structure_thm l

theorem stratified_structure_thm_length
    (l : ComputationalPaths.LinkType) :
    ComputationalPaths.StratPath.length (stratified_structure_thm l) = 2 := rfl

/-! ## What the rules keep apart -/

/-- The computational path between the invariants of two connected objects.  This is
the certificate behind the two theorems below. -/
noncomputable def stratValuePath {s : ComputationalPaths.StratSort} {a b : s.El}
    (p : ComputationalPaths.StratPath s a b) : Path (s.val a) (s.val b) :=
  p.valPath

/-- Free intersection homology groups are connected exactly when their ranks agree. -/
theorem ih_free_iff (m n : Nat) :
    Nonempty (ComputationalPaths.StratPath .ih (.free m) (.free n)) ↔ m = n :=
  ComputationalPaths.StratPath.ih_free_iff m n

/-- Exit paths from one stratum are connected exactly when they end in the same one. -/
theorem exit_target_iff (a b c : ComputationalPaths.StratumIdx) :
    Nonempty (ComputationalPaths.StratPath .exit (.exit a b) (.exit a c)) ↔ b = c :=
  ComputationalPaths.StratPath.exit_target_iff a b c

end ComputationalPaths.Path.Topology.StratifiedSpace
