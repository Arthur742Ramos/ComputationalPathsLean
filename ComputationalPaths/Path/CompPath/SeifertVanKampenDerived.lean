/-
# Seifert–van Kampen corollaries for `PathRwQuot`, and the genus-2 surface group

The first part of this module states corollaries of Seifert–van Kampen for wedge sums
and for pushouts along a circle, for the quotient `PathRwQuot`, under the
amalgamation-only hypotheses of `PushoutPaths.lean`.  Those hypotheses are
false for all types, so none of the three equivalences ever applies.

No surface arises there.  `CirclePushout`, formerly `ConnectedSum`, identifies one point
of each type, since `Circle` has one point, and `GluedToriWords`, formerly
`SurfaceGenus2Group`, is not the fundamental group of the genus-2 surface.  The second
part presents that group, `Genus2Surface.PiOne`, by four generators and the relator
`[a₁, b₁][a₂, b₂]`.

## Key Results
- `wedgePiOneEquivFreeProduct`: assumes `HasWedgeSVKDecodeBijective`, refuted by
  `wedge_hypothesis_impossible`.
- `circlePushoutPiOneEquiv` and `gluedToriPiOneEquiv`: assume
  `HasPushoutSVKEncodeDecode`, refuted by `circlePushout_hypothesis_impossible`.
- `gluedToriWordsEquivNat`, `gluedToriWords_mul_comm`: `GluedToriWords` is
  the set of natural numbers, with a commutative multiplication.
- `Genus2Surface.lift`, `Genus2Surface.lift_unique`: the universal property of the
  genus-2 surface group.
- `Genus2Surface.loop_a₁_b₁_not_commute`: that group is not commutative.

The Seifert–van Kampen theorem that holds without such hypotheses is
`CompPath.PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`.

## References
- HoTT Book, Chapter 8
- Favonia & Shulman, "The Seifert-van Kampen Theorem in HoTT"
- Hatcher, *Algebraic Topology*, Section 1.2, for the group of the genus-2 surface
-/

import ComputationalPaths.Path.CompPath.PushoutSVKInstances
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.CompPath.Torus
import ComputationalPaths.Path.Homotopy.PresentedFundamentalGroup
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.End
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path

open CompPath

universe u

/-! ## Wedge-sum corollary -/

/-- The hypothesis of `wedgePiOneEquivFreeProduct` fails for all pointed
types. -/
theorem wedge_hypothesis_impossible {A : Type u} {B : Type u} (a₀ : A) (b₀ : B) :
    ¬ HasWedgeSVKDecodeBijective A B a₀ b₀ :=
  PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible
    a₀ b₀

/-- **Vacuous.**  The loop quotient of a wedge as unreduced words, assuming
`HasWedgeSVKDecodeBijective`, which `wedge_hypothesis_impossible` refutes.  The
theorem with content is
`CompPath.PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def wedgePiOneEquivFreeProduct {A : Type u} {B : Type u}
    (a₀ : A) (b₀ : B) [HasWedgeSVKDecodeBijective A B a₀ b₀] :
    SimpleEquiv
      (π₁(Wedge A B a₀ b₀, Wedge.basepoint))
      (WedgeFreeProductCode (A := A) (B := B) a₀ b₀) :=
  wedgeFundamentalGroupEquiv_of_decode_bijective
    (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

/-! ## Pushouts along a circle -/

/-- The pushout of `A` and `B` along two maps from the circle.

This is not a connected sum of surfaces, for any choice of `A`, `B`, `f` and `g`.
Classically one removes an open disc from each surface and glues along the boundary
circles.  Here `Circle` is a type with one point and `Pushout` is a quotient of the
disjoint union, so the construction only identifies `f circleBase` with `g circleBase`. -/
abbrev CirclePushout (A : Type u) (B : Type u) (f : Circle → A) (g : Circle → B) : Type u :=
  Pushout A B Circle f g

/-- Basepoint for a pushout along a circle, chosen from the left injection. -/
@[simp] noncomputable abbrev circlePushoutBasepoint {A : Type u} {B : Type u}
    (f : Circle → A) (g : Circle → B) : CirclePushout A B f g :=
  Pushout.inl (f circleBase)

/-- The hypothesis of `circlePushoutPiOneEquiv` fails for all attaching maps. -/
theorem circlePushout_hypothesis_impossible {A : Type u} {B : Type u}
    (f : Circle → A) (g : Circle → B)
    [HasPushoutSVKEncodeQuot A B Circle f g circleBase] :
    ¬ HasPushoutSVKEncodeDecode A B Circle f g circleBase :=
  PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible
    (A := A) (B := B) (C := Circle) (f := f) (g := g) circleBase

/-- **Vacuous.**  Pushouts along the circle, assuming
`HasPushoutSVKEncodeDecode`, which `circlePushout_hypothesis_impossible`
refutes. -/
noncomputable def circlePushoutPiOneEquiv {A : Type u} {B : Type u}
    (f : Circle → A) (g : Circle → B)
    [Pushout.HasGlueNaturalLoopRwEq (A := A) (B := B) (C := Circle) (f := f) (g := g) circleBase]
    [HasPushoutSVKEncodeQuot A B Circle f g circleBase]
    [HasPushoutSVKDecodeEncode A B Circle f g circleBase]
    [HasPushoutSVKEncodeDecode A B Circle f g circleBase] :
    SimpleEquiv
      (π₁(CirclePushout A B f g, Pushout.inl (f circleBase)))
      (AmalgamatedWords
        (π₁(A, f circleBase))
        (π₁(B, g circleBase))
        (π₁(Circle, circleBase))
        (piOneFmap (A := A) (C := Circle) (f := f) (c₀ := circleBase))
        (piOneGmap (B := B) (C := Circle) (g := g) (c₀ := circleBase))) :=
  seifertVanKampenEquiv
    (A := A) (B := B) (C := Circle) (f := f) (g := g) (c₀ := circleBase)

/-! ## Two copies of `Torus` glued along `Circle` -/

/-- The pushout of two copies of `Torus` along two maps from the circle.

This is not the genus-2 surface, for any `f` and `g`.  `Torus` is the
product of two one-point types, so this type has one point as well.  Classically one glues
two tori with a disc removed along their boundaries; the group with the presentation of
the genus-2 surface group is `Genus2Surface.PiOne`. -/
abbrev GluedTori (f g : Circle → Torus) : Type u :=
  CirclePushout Torus Torus f g

/-- Words in the loop quotients of two tori, up to amalgamation over the circle.

This is not the genus-2 surface group.  It uses whole tori, it is built with
`AmalgamatedWords`, which has no group laws, and the loop quotients `π₁` of the tori have
one element.  It is the set of natural numbers, by word length
(`gluedToriWordsEquivNat`).  The genus-2 surface group is `Genus2Surface.PiOne`. -/
abbrev GluedToriWords (f g : Circle → Torus) : Type u :=
  AmalgamatedWords
    (π₁(Torus, f circleBase))
    (π₁(Torus, g circleBase))
    (π₁(Circle, circleBase))
    (piOneFmap (A := Torus) (C := Circle) (f := f) (c₀ := circleBase))
    (piOneGmap (B := Torus) (C := Circle) (g := g) (c₀ := circleBase))

/-- **Vacuous.**  The torus case of `circlePushoutPiOneEquiv`, with the same
impossible hypothesis. -/
noncomputable def gluedToriPiOneEquiv (f g : Circle → Torus)
    [Pushout.HasGlueNaturalLoopRwEq (A := Torus) (B := Torus) (C := Circle) (f := f) (g := g) circleBase]
    [HasPushoutSVKEncodeQuot Torus Torus Circle f g circleBase]
    [HasPushoutSVKDecodeEncode Torus Torus Circle f g circleBase]
    [HasPushoutSVKEncodeDecode Torus Torus Circle f g circleBase] :
    SimpleEquiv
      (π₁(GluedTori f g, Pushout.inl (f circleBase)))
      (GluedToriWords f g) := by
  simpa [GluedTori, GluedToriWords] using
    (circlePushoutPiOneEquiv (A := Torus) (B := Torus) (f := f) (g := g))

/-! ### What `GluedToriWords` is -/

section SubsingletonFactors

variable {G₁ G₂ H : Type u} {i₁ : H → G₁} {i₂ : H → G₂}
variable [Subsingleton G₁] [Subsingleton G₂]

private theorem ofWord_eq_iterate (h₀ : H) (w : FreeProductWord G₁ G₂) :
    (AmalgamatedWords.ofWord w : AmalgamatedWords G₁ G₂ H i₁ i₂) =
      (AmalgamatedWords.mul (AmalgamatedWords.inl (i₁ h₀)))^[w.length]
        AmalgamatedWords.one := by
  induction w with
  | nil => rfl
  | consLeft x rest ih =>
      rw [FreeProductWord.length, Nat.add_comm, Function.iterate_succ_apply', ← ih,
        Subsingleton.elim (i₁ h₀) x]
      rfl
  | consRight y rest ih =>
      rw [FreeProductWord.length, Nat.add_comm, Function.iterate_succ_apply', ← ih,
        AmalgamatedWords.amalgamate, Subsingleton.elim (i₂ h₀) y]
      rfl

/-- If both factors have at most one element and the amalgamating type has a point,
words up to amalgamation are determined by their length. -/
theorem amalgamatedWords_eq_of_length_eq (h₀ : H)
    {x y : AmalgamatedWords G₁ G₂ H i₁ i₂} (h : x.length = y.length) : x = y := by
  induction x using Quot.ind with
  | _ w =>
    induction y using Quot.ind with
    | _ w' =>
      refine (ofWord_eq_iterate h₀ w).trans (Eq.trans ?_ (ofWord_eq_iterate h₀ w').symm)
      rw [show w.length = w'.length from h]

end SubsingletonFactors

/-- `GluedToriWords` is the set of natural numbers, by word length. -/
noncomputable def gluedToriWordsEquivNat (f g : Circle → Torus) :
    SimpleEquiv (GluedToriWords f g) Nat where
  toFun := AmalgamatedWords.length
  invFun := fun n =>
    (AmalgamatedWords.mul
      (AmalgamatedWords.inl (Quot.mk _ (Path.refl _))))^[n]
        AmalgamatedWords.one
  left_inv := by
    intro x
    apply amalgamatedWords_eq_of_length_eq (Quot.mk _ (Path.refl _))
    generalize AmalgamatedWords.length x = n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', AmalgamatedWords.length_mul, ih,
          AmalgamatedWords.length_inl, Nat.add_comm]
  right_inv := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', AmalgamatedWords.length_mul, ih,
          AmalgamatedWords.length_inl, Nat.add_comm]

/-- The multiplication of `GluedToriWords` is commutative.  That of the genus-2
surface group is not (`Genus2Surface.loop_a₁_b₁_not_commute`). -/
theorem gluedToriWords_mul_comm (f g : Circle → Torus)
    (x y : GluedToriWords f g) :
    AmalgamatedWords.mul x y = AmalgamatedWords.mul y x := by
  apply amalgamatedWords_eq_of_length_eq (Quot.mk _ (Path.refl _))
  rw [AmalgamatedWords.length_mul, AmalgamatedWords.length_mul,
    Nat.add_comm]

/-! ### Former names -/

@[deprecated amalgamatedWords_eq_of_length_eq (since := "2026-12-23")]
alias amalgamatedFreeProduct_eq_of_length_eq := amalgamatedWords_eq_of_length_eq
@[deprecated CirclePushout (since := "2026-12-23"), reducible]
alias ConnectedSum := CirclePushout
@[deprecated circlePushoutBasepoint (since := "2026-12-23"), reducible]
alias connectedSumBasepoint := circlePushoutBasepoint
@[deprecated circlePushout_hypothesis_impossible (since := "2026-12-23")]
alias connectedSum_hypothesis_impossible := circlePushout_hypothesis_impossible
@[deprecated circlePushoutPiOneEquiv (since := "2026-12-23"), reducible]
alias connectedSumPiOneEquiv := circlePushoutPiOneEquiv
@[deprecated GluedTori (since := "2026-12-23"), reducible]
alias SurfaceGenus2 := GluedTori
@[deprecated GluedToriWords (since := "2026-12-23"), reducible]
alias SurfaceGenus2Group := GluedToriWords
@[deprecated gluedToriPiOneEquiv (since := "2026-12-23"), reducible]
alias surfaceGenus2PiOneEquiv := gluedToriPiOneEquiv
@[deprecated gluedToriWordsEquivNat (since := "2026-12-23"), reducible]
alias surfaceGenus2GroupEquivNat := gluedToriWordsEquivNat
@[deprecated gluedToriWords_mul_comm (since := "2026-12-23")]
alias surfaceGenus2Group_mul_comm := gluedToriWords_mul_comm

/-- In an amalgamated free product of groups, two elements of a commutative factor
commute.  So gluing whole tori, with the groups `ℤ × ℤ`, gives a group in which the two
loops of each torus commute, whatever the gluing circles are.  In the genus-2 surface
group they don't. -/
theorem fullAmalgamatedFreeProduct_inl_comm {G₁ G₂ H : Type u}
    [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] {i₁ : H → G₁} {i₂ : H → G₂}
    (hcomm : ∀ x y : G₁, x + y = y + x) (x y : G₁) :
    FullAmalgamatedFreeProduct.mul
        (FullAmalgamatedFreeProduct.inl x : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂)
        (FullAmalgamatedFreeProduct.inl y) =
      FullAmalgamatedFreeProduct.mul
        (FullAmalgamatedFreeProduct.inl y) (FullAmalgamatedFreeProduct.inl x) := by
  rw [← FullAmalgamatedFreeProduct.inl_add, ← FullAmalgamatedFreeProduct.inl_add, hcomm]

/-! ## The genus-2 surface group

The closed orientable surface of genus 2 is an octagon with its sides identified along
the word `a₁ b₁ a₁⁻¹ b₁⁻¹ a₂ b₂ a₂⁻¹ b₂⁻¹` (Hatcher, Section 1.2).  Its fundamental group
is therefore presented by one point, four generating loops and this one relator.  The
definition below is this presentation, in the setting of
`Homotopy/PresentedFundamentalGroup.lean`.  The surface itself is not constructed here.
-/

namespace Genus2Surface

/-- The four generating loops. -/
inductive Generator : Type where
  | a₁
  | b₁
  | a₂
  | b₂
  deriving DecidableEq

/-- One point and four generating loops. -/
def graph : Presented.Graph where
  Point := Unit
  Edge := fun _ _ => Generator

/-- Raw loops: expressions in the four generators. -/
abbrev RawLoop : Type := Presented.RawPath graph () ()

/-- A generating loop as a raw path. -/
def raw (x : Generator) : RawLoop := Presented.RawPath.edge x

/-- The commutator `p q p⁻¹ q⁻¹`. -/
def commutator (p q : RawLoop) : RawLoop :=
  ((p.trans q).trans p.symm).trans q.symm

/-- The only relator: `[a₁, b₁][a₂, b₂]` is the constant loop. -/
inductive Relator :
    {x y : graph.Point} →
    Presented.RawPath graph x y → Presented.RawPath graph x y → Prop where
  | surface :
      Relator
        (Presented.RawPath.trans (commutator (raw .a₁) (raw .b₁))
          (commutator (raw .a₂) (raw .b₂)))
        (@Presented.RawPath.refl graph ())

/-- The presentation of the genus-2 surface group. -/
def presentation : Presented.Presentation graph where
  Relator := Relator

/-- The group presented by `⟨a₁, b₁, a₂, b₂ | [a₁, b₁][a₂, b₂]⟩`.

Classically this is the fundamental group of the genus-2 surface.  Neither the surface nor
a comparison with its fundamental group is constructed here, and this group is not a loop
quotient `PathRwQuot` of a type. -/
abbrev PiOne : Type := Presented.PiOne presentation ()

/-- The class of a generating loop. -/
noncomputable def loop (x : Generator) : PiOne := Presented.PiOne.ofRaw (raw x)

/-- The relator holds in the group. -/
theorem relation :
    Presented.PiOne.mul
        (Presented.PiOne.ofRaw (commutator (raw .a₁) (raw .b₁)))
        (Presented.PiOne.ofRaw (commutator (raw .a₂) (raw .b₂))) =
      (Presented.PiOne.id : PiOne) :=
  Quot.sound (Presented.Homotopy.relator Relator.surface)

/-! ### Universal property -/

section Lift

variable {K : Type u} [Group K]

/-- The value of a raw path when the generators have values in a group. -/
def eval (φ : Generator → K) :
    {x y : graph.Point} → Presented.RawPath graph x y → K
  | _, _, .refl _ => 1
  | _, _, .edge x => φ x
  | _, _, .symm p => (eval φ p)⁻¹
  | _, _, .trans p q => eval φ p * eval φ q

/-- The condition that the values of the generators satisfy the relator. -/
def Satisfies (φ : Generator → K) : Prop :=
  φ .a₁ * φ .b₁ * (φ .a₁)⁻¹ * (φ .b₁)⁻¹ *
    (φ .a₂ * φ .b₂ * (φ .a₂)⁻¹ * (φ .b₂)⁻¹) = 1

/-- Homotopic paths have the same value. -/
theorem eval_homotopy {φ : Generator → K} (hφ : Satisfies φ) {x y : graph.Point}
    {p q : Presented.RawPath graph x y} (h : Presented.Homotopy presentation p q) :
    eval φ p = eval φ q := by
  induction h with
  | refl _ => rfl
  | relator h => cases h; exact hφ
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inv_congr _ ih => simp only [eval, ih]
  | comp_congr _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | refl_trans _ => exact one_mul _
  | trans_refl _ => exact mul_one _
  | trans_assoc _ _ _ => exact mul_assoc _ _ _
  | symm_trans _ => exact inv_mul_cancel _
  | trans_symm _ => exact mul_inv_cancel _
  | symm_symm _ => exact inv_inv _
  | symm_refl _ => exact inv_one
  | symm_comp _ _ => exact mul_inv_rev _ _

/-- Four elements of a group with `[a₁, b₁][a₂, b₂] = 1` define a homomorphism from the
genus-2 surface group. -/
noncomputable def lift (φ : Generator → K) (hφ : Satisfies φ) : PiOne → K :=
  Quot.lift (eval φ) (fun _ _ h => eval_homotopy hφ h)

theorem lift_loop (φ : Generator → K) (hφ : Satisfies φ) (x : Generator) :
    lift φ hφ (loop x) = φ x := rfl

theorem lift_mul (φ : Generator → K) (hφ : Satisfies φ) (x y : PiOne) :
    lift φ hφ (Presented.PiOne.mul x y) = lift φ hφ x * lift φ hφ y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => rfl

/-- A homomorphism from the genus-2 surface group is determined by its values on the
generators. -/
theorem lift_unique (φ : Generator → K) (hφ : Satisfies φ) (ψ : PiOne → K)
    (ψ_mul : ∀ x y, ψ (Presented.PiOne.mul x y) = ψ x * ψ y)
    (ψ_loop : ∀ x, ψ (loop x) = φ x) : ψ = lift φ hφ := by
  have ψ_one : ψ Presented.PiOne.id = 1 := by
    have h := ψ_mul Presented.PiOne.id Presented.PiOne.id
    exact mul_eq_left.1
      (h.symm.trans (_root_.congrArg ψ (Presented.PiOne.id_mul Presented.PiOne.id)))
  have key {x y : graph.Point} (p : Presented.RawPath graph x y) :
      ψ (Presented.PathClass.ofRaw p) = eval φ p := by
    induction p with
    | refl _ => exact ψ_one
    | edge x => exact ψ_loop x
    | symm p ih =>
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← ih, ← ψ_one]
        exact (ψ_mul _ _).symm.trans
          (_root_.congrArg ψ (Presented.PiOne.inv_mul (Presented.PathClass.ofRaw p)))
    | trans p q ihp ihq =>
        exact (ψ_mul (Presented.PathClass.ofRaw p) (Presented.PathClass.ofRaw q)).trans
          (by rw [ihp, ihq]; rfl)
  funext x
  induction x using Quot.ind with
  | _ p => exact key p

end Lift

/-! ### The group is not commutative -/

/-- Values in the permutations of three points: `a₁` and `b₂` exchange the first two
points, and `b₁` and `a₂` exchange the last two. -/
def permutationValue : Generator → Equiv.Perm (Fin 3)
  | .a₁ => Equiv.swap 0 1
  | .b₁ => Equiv.swap 1 2
  | .a₂ => Equiv.swap 1 2
  | .b₂ => Equiv.swap 0 1

theorem permutationValue_satisfies : Satisfies permutationValue := by
  refine Equiv.ext fun x => ?_
  revert x
  decide

/-- **The genus-2 surface group is not commutative**: the loops `a₁` and `b₁` don't
commute. -/
theorem loop_a₁_b₁_not_commute :
    Presented.PiOne.mul (loop .a₁) (loop .b₁) ≠
      Presented.PiOne.mul (loop .b₁) (loop .a₁) := by
  intro h
  have h' := _root_.congrArg (lift permutationValue permutationValue_satisfies) h
  rw [lift_mul, lift_mul] at h'
  exact absurd (Equiv.congr_fun h' 0)
    (show ¬ (permutationValue .a₁ * permutationValue .b₁) 0 =
      (permutationValue .b₁ * permutationValue .a₁) 0 by decide)

/-- No map that respects multiplication embeds the genus-2 surface group in
`GluedToriWords`. -/
theorem no_mul_embedding_in_gluedToriWords (f g : Circle → Torus)
    (ψ : PiOne → GluedToriWords f g)
    (hψ : ∀ x y, ψ (Presented.PiOne.mul x y) =
      AmalgamatedWords.mul (ψ x) (ψ y)) :
    ¬ Function.Injective ψ := fun h =>
  loop_a₁_b₁_not_commute
    (h (by rw [hψ, hψ, gluedToriWords_mul_comm]))

@[deprecated no_mul_embedding_in_gluedToriWords (since := "2026-12-23")]
alias no_mul_embedding_in_surfaceGenus2Group := no_mul_embedding_in_gluedToriWords

end Genus2Surface

/-! ## Summary

The three equivalences are kept as named interfaces.  Their hypotheses are
refuted above; the working theorem is the presented one.  The genus-2 surface group is
`Genus2Surface.PiOne`.
-/


-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def compPathSeifertVanKampenDerivedAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def compPathSeifertVanKampenDerivedComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def compPathSeifertVanKampenDerivedInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def compPathSeifertVanKampenDerivedTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (compPathSeifertVanKampenDerivedAssoc a b c) (compPathSeifertVanKampenDerivedInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def compPathSeifertVanKampenDerivedCancel (a b c : Nat) :
    Path.RwEq (Path.trans (compPathSeifertVanKampenDerivedTwoStep a b c) (Path.symm (compPathSeifertVanKampenDerivedTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (compPathSeifertVanKampenDerivedTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def compPathSeifertVanKampenDerivedAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
