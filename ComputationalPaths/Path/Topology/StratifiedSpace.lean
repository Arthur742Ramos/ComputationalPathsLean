/-
# StratifiedSpace

Stratified spaces via computational paths.

This module defines, in the namespace `ComputationalPaths`, a few small
term languages with rewrite rules.  The end of the file restates some chains of rules in
`ComputationalPaths.Path.Topology.StratifiedSpace`.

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

import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths

/-! # A rewriting system for stratified spaces

Eight small term languages, one for each kind of object: strata, perversities,
intersection homology groups, stalks of IC sheaves, links, Morse data, exit paths and
the pieces of a t-structure.  `StratStep` lists rewrite rules for each of them.

The rules are assumed, not proved from a definition of stratified spaces, and most of
them are weaker than equality:

* A path between strata or perversities follows the frontier relation or the order in
  either direction.  It does not say that the two are equal.
* A path between links says that the two spaces are built from the same link, for
  example a link and the cone on it.  It is not a homeomorphism.
* `bbdTStructure` relates the two halves of a t-structure, which are different
  subcategories.

`StratStep.val_eq` shows that the rules keep a number that depends on the kind of
term, so they don't connect everything.  `StratPath.ih_free_iff`,
`StratPath.ic_shifted_iff`, `StratPath.link_sphere_iff`, `StratPath.morse_iff`,
`StratPath.exit_target_iff`, `StratPath.custom_perversity_iff` and
`StratPath.top_not_frontier` say what they keep apart. -/

-- ═══════════════════════════════════════════════════════════════
-- SECTION 1: Core Domain Types
-- ═══════════════════════════════════════════════════════════════

inductive StratumIdx : Type where
  | bottom : StratumIdx
  | mid : Nat → StratumIdx
  | top : StratumIdx

inductive Perversity : Type where
  | zero : Perversity
  | middle : Perversity
  | topPerv : Perversity
  | custom : Nat → Perversity
  /-- The complementary perversity `k - p`. -/
  | dual : Nat → Perversity → Perversity

inductive IHGroup : Type where
  | trivial : IHGroup
  | free : Nat → IHGroup
  | torsion : Nat → IHGroup
  | direct : IHGroup → IHGroup → IHGroup

inductive ICSheafStalk : Type where
  | zero : ICSheafStalk
  | base : ICSheafStalk
  | shifted : Nat → ICSheafStalk → ICSheafStalk
  | truncated : Nat → ICSheafStalk → ICSheafStalk

inductive LinkType : Type where
  | sphere : Nat → LinkType
  | cone : LinkType → LinkType
  | suspension : LinkType → LinkType
  | product : LinkType → LinkType → LinkType
  | homotopyLink : LinkType

inductive MorseData : Type where
  | regular : MorseData
  | critical : Nat → Nat → MorseData
  | degenerate : MorseData

inductive ExitPathCat : Type where
  | identity : ExitPathCat
  | exit : StratumIdx → StratumIdx → ExitPathCat
  | compose : ExitPathCat → ExitPathCat → ExitPathCat

inductive BBDComponent : Type where
  | pLeZero : BBDComponent
  | pGeZero : BBDComponent
  | heart : BBDComponent
  | perverse : Perversity → BBDComponent

-- ═══════════════════════════════════════════════════════════════
-- SECTION 2: Stratified Space Steps
-- ═══════════════════════════════════════════════════════════════

/-- The kinds of terms. -/
inductive StratSort : Type where
  | stratum | perversity | ih | stalk | link | morse | exit | bbd

/-- The terms of each kind. -/
@[reducible] def StratSort.El : StratSort → Type
  | .stratum => StratumIdx
  | .perversity => Perversity
  | .ih => IHGroup
  | .stalk => ICSheafStalk
  | .link => LinkType
  | .morse => MorseData
  | .exit => ExitPathCat
  | .bbd => BBDComponent

/-- Terms with one hole: `StratCtx s t` takes a term of kind `s` and gives one of kind
`t`.  Congruence is stated for these contexts.  Arbitrary functions between the kinds
would relate every two terms. -/
inductive StratCtx (s : StratSort) : StratSort → Type where
  | hole : StratCtx s s
  | dual : Nat → StratCtx s .perversity → StratCtx s .perversity
  | direct₁ : StratCtx s .ih → IHGroup → StratCtx s .ih
  | direct₂ : IHGroup → StratCtx s .ih → StratCtx s .ih
  | shifted : Nat → StratCtx s .stalk → StratCtx s .stalk
  | truncated : Nat → StratCtx s .stalk → StratCtx s .stalk
  | cone : StratCtx s .link → StratCtx s .link
  | suspension : StratCtx s .link → StratCtx s .link
  | product₁ : StratCtx s .link → LinkType → StratCtx s .link
  | product₂ : LinkType → StratCtx s .link → StratCtx s .link
  | compose₁ : StratCtx s .exit → ExitPathCat → StratCtx s .exit
  | compose₂ : ExitPathCat → StratCtx s .exit → StratCtx s .exit
  | perverse : StratCtx s .perversity → StratCtx s .bbd

/-- Put a term into the hole. -/
def StratCtx.fill {s : StratSort} : {t : StratSort} → StratCtx s t → s.El → t.El
  | _, .hole, e => e
  | _, .dual k C, e => Perversity.dual k (C.fill e)
  | _, .direct₁ C y, e => IHGroup.direct (C.fill e) y
  | _, .direct₂ x C, e => IHGroup.direct x (C.fill e)
  | _, .shifted n C, e => ICSheafStalk.shifted n (C.fill e)
  | _, .truncated n C, e => ICSheafStalk.truncated n (C.fill e)
  | _, .cone C, e => LinkType.cone (C.fill e)
  | _, .suspension C, e => LinkType.suspension (C.fill e)
  | _, .product₁ C y, e => LinkType.product (C.fill e) y
  | _, .product₂ x C, e => LinkType.product x (C.fill e)
  | _, .compose₁ C y, e => ExitPathCat.compose (C.fill e) y
  | _, .compose₂ x C, e => ExitPathCat.compose x (C.fill e)
  | _, .perverse C, e => BBDComponent.perverse (C.fill e)

inductive StratStep : (s : StratSort) → s.El → s.El → Type where
  | refl : {s : StratSort} → (a : s.El) → StratStep s a a
  | symm : {s : StratSort} → {a b : s.El} → StratStep s a b → StratStep s b a
  | trans : {s : StratSort} → {a b c : s.El} →
      StratStep s a b → StratStep s b c → StratStep s a c
  | congrArg : {s t : StratSort} → {a₁ a₂ : s.El} →
      (C : StratCtx s t) → StratStep s a₁ a₂ → StratStep t (C.fill a₁) (C.fill a₂)
  -- Whitney stratification
  | whitneyA : {s : StratSort} → (a : s.El) → StratStep s a a
  -- Frontier condition
  | frontierCond : StratStep .stratum (StratumIdx.mid n) StratumIdx.bottom
  | frontierClosure : StratStep .stratum (StratumIdx.mid (n + 1)) (StratumIdx.mid n)
  -- Link/Star decomposition
  | linkDecomp : StratStep .link (LinkType.cone l) (LinkType.product l (LinkType.sphere 0))
  | starDecomp : StratStep .link (LinkType.product (LinkType.cone l) (LinkType.sphere n))
      (LinkType.cone (LinkType.suspension l))
  | conicalNbhd : StratStep .link l (LinkType.cone l)
  | coneSuspension : StratStep .link (LinkType.cone (LinkType.suspension l))
      (LinkType.product (LinkType.cone l) (LinkType.sphere 1))
  -- Perversity
  | pervZeroMiddle : StratStep .perversity Perversity.zero Perversity.middle
  | pervMiddleTop : StratStep .perversity Perversity.middle Perversity.topPerv
  | pervDual : StratStep .perversity (Perversity.dual k (Perversity.custom n))
      (Perversity.custom (k - n))
  -- Intersection homology
  | ihPoincare : StratStep .ih (IHGroup.free n) (IHGroup.free n)
  | ihDirectSum : StratStep .ih (IHGroup.direct a b) (IHGroup.direct b a)
  | ihTrivial : StratStep .ih (IHGroup.torsion 0) IHGroup.trivial
  -- IC sheaves
  | icNormalization : StratStep .stalk s (ICSheafStalk.truncated 0 s)
  | icShift : StratStep .stalk (ICSheafStalk.shifted n (ICSheafStalk.shifted m s))
      (ICSheafStalk.shifted (n + m) s)
  | icTruncCompose : StratStep .stalk
      (ICSheafStalk.truncated n (ICSheafStalk.truncated m s))
      (ICSheafStalk.truncated (min n m) s)
  -- BBD
  | bbdHeartPerverse : StratStep .bbd BBDComponent.heart
      (BBDComponent.perverse Perversity.middle)
  | bbdTStructure : StratStep .bbd BBDComponent.pLeZero BBDComponent.pGeZero
  -- Morse
  | morseRegular : StratStep .morse MorseData.regular (MorseData.critical 0 0)
  | morseSymmetry : StratStep .morse (MorseData.critical n m) (MorseData.critical m n)
  -- Exit paths
  | exitCompose : StratStep .exit
      (ExitPathCat.compose (ExitPathCat.exit a b) (ExitPathCat.exit b c))
      (ExitPathCat.exit a c)
  | exitIdentity : StratStep .exit
      (ExitPathCat.compose ExitPathCat.identity (ExitPathCat.exit a b))
      (ExitPathCat.exit a b)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 3: Path Type
-- ═══════════════════════════════════════════════════════════════

inductive StratPath : (s : StratSort) → s.El → s.El → Type where
  | nil : {s : StratSort} → (a : s.El) → StratPath s a a
  | cons : {s : StratSort} → {a b c : s.El} →
      StratStep s a b → StratPath s b c → StratPath s a c

namespace StratPath

noncomputable def trans {s : StratSort} {a b c : s.El} (p : StratPath s a b) (q : StratPath s b c) :
    StratPath s a c :=
  match p with
  | .nil _ => q
  | .cons t rest => .cons t (rest.trans q)

noncomputable def symm {s : StratSort} {a b : s.El} (p : StratPath s a b) : StratPath s b a :=
  match p with
  | .nil _ => .nil _
  | .cons t rest => rest.symm.trans (.cons (.symm t) (.nil _))

noncomputable def congrArg {s t : StratSort} {a b : s.El} (C : StratCtx s t)
    (p : StratPath s a b) : StratPath t (C.fill a) (C.fill b) :=
  match p with
  | .nil _ => .nil _
  | .cons t rest => .cons (.congrArg C t) (congrArg C rest)

noncomputable def length {s : StratSort} {a b : s.El} (p : StratPath s a b) : Nat :=
  match p with
  | .nil _ => 0
  | .cons _ rest => 1 + rest.length

/-- Concatenation adds the lengths of stratified paths. -/
theorem length_trans {s : StratSort} {a b c : s.El}
    (p : StratPath s a b) (q : StratPath s b c) :
    (p.trans q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [StratPath.trans, StratPath.length]
  | cons _ rest ih =>
      simp [StratPath.trans, StratPath.length, ih, Nat.add_assoc]

end StratPath

/-! ### What the rules keep -/

/-- One for the open stratum, zero for all others. -/
def StratumIdx.val : StratumIdx → Int
  | .bottom | .mid _ => 0
  | .top => 1

/-- A different height for each stratum. -/
def StratumIdx.height : StratumIdx → Int
  | .bottom => 0
  | .top => 1
  | .mid n => n + 2

/-- The value of a perversity: the ordered chain `zero ≤ middle ≤ top` has value zero. -/
def Perversity.val : Perversity → Nat
  | .zero | .middle | .topPerv => 0
  | .custom n => n + 1
  | .dual k p => k - (p.val - 1) + 1

/-- The rank of an intersection homology group. -/
def IHGroup.rank : IHGroup → Nat
  | .trivial | .torsion _ => 0
  | .free n => n
  | .direct a b => a.rank + b.rank

/-- The total shift of a stalk. -/
def ICSheafStalk.shift : ICSheafStalk → Nat
  | .zero | .base => 0
  | .shifted n x => n + x.shift
  | .truncated _ x => x.shift

/-- The dimension of the sphere that a space is built from. -/
def LinkType.core : LinkType → Int
  | .sphere n => n
  | .homotopyLink => -1
  | .cone l | .suspension l | .product l _ => l.core

/-- The sum of the two indices, or `-1` for a degenerate point. -/
def MorseData.val : MorseData → Int
  | .regular => 0
  | .critical n m => n + m
  | .degenerate => -1

/-- The change of height along an exit path. -/
def ExitPathCat.val : ExitPathCat → Int
  | .identity => 0
  | .exit a b => b.height - a.height
  | .compose p q => p.val + q.val

/-- The value of a piece of a t-structure. -/
def BBDComponent.val : BBDComponent → Int
  | .pLeZero | .pGeZero => 0
  | .heart => 1
  | .perverse p => p.val + 1

/-- The value of a term of any kind. -/
def StratSort.val : (s : StratSort) → s.El → Int
  | .stratum, x => StratumIdx.val x
  | .perversity, x => Perversity.val x
  | .ih, x => IHGroup.rank x
  | .stalk, x => ICSheafStalk.shift x
  | .link, x => LinkType.core x
  | .morse, x => MorseData.val x
  | .exit, x => ExitPathCat.val x
  | .bbd, x => BBDComponent.val x

/-- Equal values stay equal inside a context. -/
theorem StratCtx.val_fill {s t : StratSort} (C : StratCtx s t) {a b : s.El}
    (h : s.val a = s.val b) : t.val (C.fill a) = t.val (C.fill b) := by
  induction C with
  | hole => exact h
  | product₂ x C _ => rfl
  | _ =>
    simp only [StratCtx.fill, StratSort.val, Perversity.val, IHGroup.rank,
      ICSheafStalk.shift, LinkType.core, ExitPathCat.val, BBDComponent.val] at *
    omega

set_option linter.unusedSimpArgs false in
/-- Every step keeps the value. -/
theorem StratStep.val_eq {s : StratSort} {a b : s.El} (t : StratStep s a b) :
    s.val a = s.val b := by
  induction t with
  | refl | whitneyA => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.val_fill ih
  | _ =>
    simp only [StratSort.val, StratumIdx.val, Perversity.val, IHGroup.rank,
      ICSheafStalk.shift, LinkType.core, MorseData.val, ExitPathCat.val,
      BBDComponent.val] <;> omega

namespace StratPath

/-- Every path keeps the value. -/
theorem val_eq {s : StratSort} {a b : s.El} (p : StratPath s a b) : s.val a = s.val b := by
  induction p with
  | nil _ => rfl
  | cons t _ ih => exact t.val_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def valPath {s : StratSort} {a b : s.El} (p : StratPath s a b) :
    Path (s.val a) (s.val b) :=
  Path.stepChain p.val_eq

/-- The frontier relation never reaches the open stratum from below. -/
theorem top_not_frontier (n : Nat) :
    ¬ Nonempty (StratPath .stratum (StratumIdx.mid n) StratumIdx.top) := by
  rintro ⟨p⟩
  exact absurd p.val_eq (by simp [StratSort.val, StratumIdx.val])

/-- Different numerical perversities are not connected. -/
theorem custom_perversity_iff (m n : Nat) :
    Nonempty (StratPath .perversity (Perversity.custom m) (Perversity.custom n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [StratSort.val, Perversity.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- Free groups of different ranks are not connected. -/
theorem ih_free_iff (m n : Nat) :
    Nonempty (StratPath .ih (IHGroup.free m) (IHGroup.free n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [StratSort.val, IHGroup.rank] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- Different shifts of the base stalk are not connected. -/
theorem ic_shifted_iff (m n : Nat) :
    Nonempty (StratPath .stalk (ICSheafStalk.shifted m .base) (ICSheafStalk.shifted n .base)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [StratSort.val, ICSheafStalk.shift] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- Cones on spheres of different dimensions are not connected. -/
theorem link_sphere_iff (m n : Nat) :
    Nonempty (StratPath .link (LinkType.cone (.sphere m)) (LinkType.cone (.sphere n))) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [StratSort.val, LinkType.core] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- The data `(m, 0)` and `(0, n)` are connected exactly when `m = n`. -/
theorem morse_iff (m n : Nat) :
    Nonempty (StratPath .morse (MorseData.critical m 0) (MorseData.critical 0 n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [StratSort.val, MorseData.val] at h
    omega
  · rintro rfl
    exact ⟨.cons .morseSymmetry (.nil _)⟩

/-- The height tells the strata apart. -/
theorem _root_.ComputationalPaths.StratumIdx.height_injective {a b : StratumIdx}
    (h : a.height = b.height) : a = b := by
  cases a <;> cases b <;> simp only [StratumIdx.height] at h <;> first | rfl | omega | skip
  rename_i m n
  have : m = n := by omega
  rw [this]

/-- An exit path from `a` to `b` is connected to an exit path from `a` to `c` exactly
when `b = c`. -/
theorem exit_target_iff (a b c : StratumIdx) :
    Nonempty (StratPath .exit (ExitPathCat.exit a b) (ExitPathCat.exit a c)) ↔ b = c := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [StratSort.val, ExitPathCat.val] at h
    exact StratumIdx.height_injective (by omega)
  · rintro rfl
    exact ⟨.nil _⟩

-- ═══════════════════════════════════════════════════════════════
-- SECTION 4: Whitney Stratification
-- ═══════════════════════════════════════════════════════════════

noncomputable def whitney_a_refl {s : StratSort} (a : s.El) : StratPath s a a :=
  .cons (.whitneyA a) (.nil a)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 5: Frontier Condition
-- ═══════════════════════════════════════════════════════════════

noncomputable def frontier_to_bottom (n : Nat) : StratPath .stratum (StratumIdx.mid n) StratumIdx.bottom :=
  .cons .frontierCond (.nil _)

noncomputable def frontier_adjacent (n : Nat) : StratPath .stratum (StratumIdx.mid (n + 1)) (StratumIdx.mid n) :=
  .cons .frontierClosure (.nil _)

noncomputable def frontier_chain_two (n : Nat) :
    StratPath .stratum (StratumIdx.mid (n + 2)) (StratumIdx.mid n) :=
  (frontier_adjacent (n + 1)).trans (frontier_adjacent n)

noncomputable def frontier_to_bottom_via_closure (n : Nat) :
    StratPath .stratum (StratumIdx.mid (n + 1)) StratumIdx.bottom :=
  (frontier_adjacent n).trans (frontier_to_bottom n)

/-- The adjacent-frontier route has two recorded stratification steps. -/
noncomputable def frontier_chain_length_path (n : Nat) :
    Path (frontier_to_bottom_via_closure n).length 2 :=
  Path.trans
    (Path.stepChain
      (length_trans (frontier_adjacent n) (frontier_to_bottom n)))
    (Path.stepChain
      (show (frontier_adjacent n).length +
          (frontier_to_bottom n).length = 2 by rfl))

/-- The frontier-chain length calculation is coherently invertible. -/
noncomputable def frontier_chain_length_coherence (n : Nat) :
    Path.RwEq
      (Path.trans (frontier_chain_length_path n)
        (Path.symm (frontier_chain_length_path n)))
      (Path.refl (frontier_to_bottom_via_closure n).length) :=
  Path.rweq_cmpA_inv_right (frontier_chain_length_path n)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 6: Link/Star Decomposition
-- ═══════════════════════════════════════════════════════════════

noncomputable def link_cone_decomp (l : LinkType) :
    StratPath .link (LinkType.cone l) (LinkType.product l (LinkType.sphere 0)) :=
  .cons .linkDecomp (.nil _)

noncomputable def star_decomp (l : LinkType) (n : Nat) :
    StratPath .link (LinkType.product (LinkType.cone l) (LinkType.sphere n))
      (LinkType.cone (LinkType.suspension l)) :=
  .cons .starDecomp (.nil _)

noncomputable def conical_nbhd (l : LinkType) : StratPath .link l (LinkType.cone l) :=
  .cons .conicalNbhd (.nil _)

noncomputable def double_conical (l : LinkType) :
    StratPath .link l (LinkType.cone (LinkType.cone l)) :=
  (conical_nbhd l).trans (conical_nbhd (LinkType.cone l))

noncomputable def cone_susp_decomp (l : LinkType) :
    StratPath .link (LinkType.cone (LinkType.suspension l))
      (LinkType.product (LinkType.cone l) (LinkType.sphere 1)) :=
  .cons .coneSuspension (.nil _)

noncomputable def link_cone_product_chain (l : LinkType) :
    StratPath .link l (LinkType.product l (LinkType.sphere 0)) :=
  (conical_nbhd l).trans (link_cone_decomp l)

noncomputable def link_decomp_symm (l : LinkType) :
    StratPath .link (LinkType.product l (LinkType.sphere 0)) (LinkType.cone l) :=
  (link_cone_decomp l).symm

-- ═══════════════════════════════════════════════════════════════
-- SECTION 7: Intersection Homology & Perversity
-- ═══════════════════════════════════════════════════════════════

noncomputable def perv_zero_le_middle : StratPath .perversity Perversity.zero Perversity.middle :=
  .cons .pervZeroMiddle (.nil _)

noncomputable def perv_middle_le_top : StratPath .perversity Perversity.middle Perversity.topPerv :=
  .cons .pervMiddleTop (.nil _)

noncomputable def perv_full_chain : StratPath .perversity Perversity.zero Perversity.topPerv :=
  perv_zero_le_middle.trans perv_middle_le_top

noncomputable def perv_dual (n k : Nat) :
    StratPath .perversity (Perversity.dual k (Perversity.custom n))
      (Perversity.custom (k - n)) :=
  .cons .pervDual (.nil _)

noncomputable def ih_poincare (n : Nat) : StratPath .ih (IHGroup.free n) (IHGroup.free n) :=
  .cons .ihPoincare (.nil _)

noncomputable def ih_direct_sum_comm (a b : IHGroup) :
    StratPath .ih (IHGroup.direct a b) (IHGroup.direct b a) :=
  .cons .ihDirectSum (.nil _)

noncomputable def ih_torsion_trivial : StratPath .ih (IHGroup.torsion 0) IHGroup.trivial :=
  .cons .ihTrivial (.nil _)

noncomputable def ih_direct_sum_double_comm (a b : IHGroup) :
    StratPath .ih (IHGroup.direct a b) (IHGroup.direct a b) :=
  (ih_direct_sum_comm a b).trans (ih_direct_sum_comm b a)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 8: IC Sheaves
-- ═══════════════════════════════════════════════════════════════

noncomputable def ic_normalization (s : ICSheafStalk) :
    StratPath .stalk s (ICSheafStalk.truncated 0 s) :=
  .cons .icNormalization (.nil _)

noncomputable def ic_shift_compose (n m : Nat) (s : ICSheafStalk) :
    StratPath .stalk (ICSheafStalk.shifted n (ICSheafStalk.shifted m s))
      (ICSheafStalk.shifted (n + m) s) :=
  .cons .icShift (.nil _)

noncomputable def ic_trunc_compose (n m : Nat) (s : ICSheafStalk) :
    StratPath .stalk (ICSheafStalk.truncated n (ICSheafStalk.truncated m s))
      (ICSheafStalk.truncated (min n m) s) :=
  .cons .icTruncCompose (.nil _)

noncomputable def ic_norm_then_trunc (_n : Nat) (s : ICSheafStalk) :
    StratPath .stalk (ICSheafStalk.truncated 0 s)
      (ICSheafStalk.truncated 0 (ICSheafStalk.truncated 0 s)) :=
  .cons (.congrArg (.truncated 0 .hole) .icNormalization) (.nil _)

noncomputable def ic_double_norm (s : ICSheafStalk) :
    StratPath .stalk s (ICSheafStalk.truncated (min 0 0) s) :=
  (ic_normalization s).trans
    (.cons (.congrArg (.truncated 0 .hole) .icNormalization)
      (.cons .icTruncCompose (.nil _)))

noncomputable def ic_norm_symm (s : ICSheafStalk) :
    StratPath .stalk (ICSheafStalk.truncated 0 s) s :=
  (ic_normalization s).symm

-- ═══════════════════════════════════════════════════════════════
-- SECTION 9: BBD / Decomposition Theorem
-- ═══════════════════════════════════════════════════════════════

noncomputable def bbd_heart_perverse :
    StratPath .bbd BBDComponent.heart (BBDComponent.perverse Perversity.middle) :=
  .cons .bbdHeartPerverse (.nil _)

noncomputable def bbd_t_structure :
    StratPath .bbd BBDComponent.pLeZero BBDComponent.pGeZero :=
  .cons .bbdTStructure (.nil _)

noncomputable def bbd_t_symm :
    StratPath .bbd BBDComponent.pGeZero BBDComponent.pLeZero :=
  bbd_t_structure.symm

noncomputable def bbd_t_roundtrip :
    StratPath .bbd BBDComponent.pLeZero BBDComponent.pLeZero :=
  bbd_t_structure.trans bbd_t_symm

-- ═══════════════════════════════════════════════════════════════
-- SECTION 10: Stratified Morse Theory
-- ═══════════════════════════════════════════════════════════════

noncomputable def morse_regular_critical :
    StratPath .morse MorseData.regular (MorseData.critical 0 0) :=
  .cons .morseRegular (.nil _)

noncomputable def morse_index_symm (n m : Nat) :
    StratPath .morse (MorseData.critical n m) (MorseData.critical m n) :=
  .cons .morseSymmetry (.nil _)

noncomputable def morse_double_symm (n m : Nat) :
    StratPath .morse (MorseData.critical n m) (MorseData.critical n m) :=
  (morse_index_symm n m).trans (morse_index_symm m n)

noncomputable def morse_regular_to_symm :
    StratPath .morse MorseData.regular (MorseData.critical 0 0) :=
  morse_regular_critical.trans (morse_double_symm 0 0)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 11: Exit Paths
-- ═══════════════════════════════════════════════════════════════

noncomputable def exit_compose (a b c : StratumIdx) :
    StratPath .exit
      (ExitPathCat.compose (ExitPathCat.exit a b) (ExitPathCat.exit b c))
      (ExitPathCat.exit a c) :=
  .cons .exitCompose (.nil _)

noncomputable def exit_left_id (a b : StratumIdx) :
    StratPath .exit
      (ExitPathCat.compose ExitPathCat.identity (ExitPathCat.exit a b))
      (ExitPathCat.exit a b) :=
  .cons .exitIdentity (.nil _)

noncomputable def exit_compose_symm (a b c : StratumIdx) :
    StratPath .exit (ExitPathCat.exit a c)
      (ExitPathCat.compose (ExitPathCat.exit a b) (ExitPathCat.exit b c)) :=
  (exit_compose a b c).symm

noncomputable def exit_functorial {t : StratSort} (C : StratCtx .exit t) (a b c : StratumIdx) :
    StratPath t
      (C.fill (ExitPathCat.compose (ExitPathCat.exit a b) (ExitPathCat.exit b c)))
      (C.fill (ExitPathCat.exit a c)) :=
  (exit_compose a b c).congrArg C

/-- Remove an identity in front, then compose the two exits. -/
noncomputable def exit_id_then_compose (a b c : StratumIdx) :
    StratPath .exit
      (ExitPathCat.compose
        (ExitPathCat.compose ExitPathCat.identity (ExitPathCat.exit a b))
        (ExitPathCat.exit b c))
      (ExitPathCat.exit a c) :=
  ((exit_left_id a b).congrArg (.compose₁ .hole (ExitPathCat.exit b c))).trans
    (exit_compose a b c)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 12: Conical Structure
-- ═══════════════════════════════════════════════════════════════

noncomputable def stratified_structure_thm (l : LinkType) :
    StratPath .link l (LinkType.product l (LinkType.sphere 0)) :=
  (conical_nbhd l).trans (link_cone_decomp l)

end StratPath

end ComputationalPaths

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
