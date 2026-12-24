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
apart is in the section "What the rules keep apart".

The last section is independent of the rules.  It has the perversities of Goresky and
MacPherson as functions `Nat → Int`: `IsGMPerversity`, the zero, top and two middle
perversities, and the complement `gmDual`, which keeps the conditions.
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

/-! ## The perversities of Goresky and MacPherson

Goresky and MacPherson ("Intersection homology theory", 1980) call a function `p` of the
codimension `k ≥ 2` a perversity if `p 2 = 0` and `p k ≤ p (k + 1) ≤ p k + 1`.  Here the
argument is `n = k - 2`.  The zero, top and two middle perversities satisfy the conditions, and
the complement of a function satisfies them exactly if the function does
(`gmDual_isGMPerversity_iff`). -/

/-- The zero perversity. -/
def zeroPerversity : Nat → Int := fun _ => 0

/-- The conditions of Goresky and MacPherson, for a function of the codimension minus 2. -/
structure IsGMPerversity (p : Nat → Int) : Prop where
  /-- The value in codimension 2 is zero. -/
  zero : p 0 = 0
  /-- The function doesn't decrease. -/
  mono : ∀ n, p n ≤ p (n + 1)
  /-- It grows by at most 1. -/
  step : ∀ n, p (n + 1) ≤ p n + 1

/-- Such a function lies between the zero perversity and the top perversity `n`. -/
theorem IsGMPerversity.bounds {p : Nat → Int} (h : IsGMPerversity p) (n : Nat) :
    0 ≤ p n ∧ p n ≤ (n : Int) := by
  induction n with
  | zero => rw [h.zero]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | succ n ih =>
    have h1 := h.mono n
    have h2 := h.step n
    omega

/-- The top perversity `k - 2` in codimension `k`. -/
def gmTop : Nat → Int := fun n => (n : Int)

/-- The lower middle perversity, `(k - 2) / 2` rounded down in codimension `k`. -/
def gmMiddle : Nat → Int := fun n => (n : Int) / 2

/-- The upper middle perversity, `(k - 2) / 2` rounded up in codimension `k`. -/
def gmUpperMiddle : Nat → Int := fun n => ((n : Int) + 1) / 2

/-- The complementary perversity: the top perversity minus `p`. -/
def gmDual (p : Nat → Int) : Nat → Int := fun n => gmTop n - p n

theorem zeroPerversity_isGMPerversity : IsGMPerversity zeroPerversity where
  zero := rfl
  mono := fun _ => Int.le_refl 0
  step := fun _ => Int.le_of_lt Int.zero_lt_one

theorem gmMiddle_isGMPerversity : IsGMPerversity gmMiddle where
  zero := rfl
  mono := fun n => by unfold gmMiddle; omega
  step := fun n => by unfold gmMiddle; omega

/-- Taking the complement twice gives the perversity back. -/
noncomputable def gmDual_gmDual (p : Nat → Int) : Path (gmDual (gmDual p)) p :=
  Path.stepChain (funext fun n => by unfold gmDual; omega)

/-- The complement of a perversity in the sense of Goresky and MacPherson is one. -/
theorem IsGMPerversity.gmDual {p : Nat → Int} (h : IsGMPerversity p) :
    IsGMPerversity (gmDual p) where
  zero := by
    show (0 : Int) - p 0 = 0
    rw [h.zero]; rfl
  mono := fun n => by
    have h1 := h.step n
    show (n : Int) - p n ≤ ((n + 1 : Nat) : Int) - p (n + 1)
    omega
  step := fun n => by
    have h1 := h.mono n
    show ((n + 1 : Nat) : Int) - p (n + 1) ≤ (n : Int) - p n + 1
    omega

/-- And only of such a perversity. -/
theorem gmDual_isGMPerversity_iff (p : Nat → Int) :
    IsGMPerversity (gmDual p) ↔ IsGMPerversity p := by
  refine ⟨fun h => ?_, IsGMPerversity.gmDual⟩
  have h1 := h.gmDual
  rwa [(gmDual_gmDual p).toEq] at h1

/-- The complement of the zero perversity is the top perversity. -/
noncomputable def gmDual_zero : Path (gmDual zeroPerversity) gmTop :=
  Path.stepChain (funext fun n => Int.sub_zero (n : Int))

theorem gmTop_isGMPerversity : IsGMPerversity gmTop :=
  gmDual_zero.toEq ▸ zeroPerversity_isGMPerversity.gmDual

/-- The complement of the lower middle perversity is the upper middle perversity. -/
noncomputable def gmDual_gmMiddle : Path (gmDual gmMiddle) gmUpperMiddle :=
  Path.stepChain (funext fun n => by unfold gmDual gmTop gmMiddle gmUpperMiddle; omega)

theorem gmUpperMiddle_isGMPerversity : IsGMPerversity gmUpperMiddle :=
  gmDual_gmMiddle.toEq ▸ gmMiddle_isGMPerversity.gmDual

/-- The lower middle perversity is its own complement in the even codimensions and in no
other. -/
theorem gmDual_gmMiddle_eq_iff (n : Nat) : gmDual gmMiddle n = gmMiddle n ↔ n % 2 = 0 := by
  unfold gmDual gmTop gmMiddle
  omega

end ComputationalPaths.Path.Topology.StratifiedSpace
