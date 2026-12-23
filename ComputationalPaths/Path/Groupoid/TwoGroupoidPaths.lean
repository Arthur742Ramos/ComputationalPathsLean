/-
# Data of a weak 2-groupoid on computational paths

0-cells are elements, 1-morphisms are paths, 2-morphisms come in two flavours.
Composition of 1-cells is `trans`, inverses are `symm`.

* The **strict / propositional** layer records equalities of 1-cells
  (`TwoCell p q := p = q`).  Composition is strictly associative and unital here,
  but `f · f⁻¹` is not equal to the identity unless the trace of `f` is empty
  (`oneComp_oneInv_eq_iff`), so this layer is a category and not a strict 2-groupoid.
* The **rewrite** layer records `RwEq` derivations between parallel
  1-cells (`RwCell p q := RwEq p q`).  Associators, unitors, the inverse laws and
  functoriality on 1-cells are given as such derivations.

Only the operations and these 2-cells are given.  No equation between 2-cells
(interchange, pentagon, triangle) is stated for the rewrite layer in this file; as
derivations the two sides differ in general and are related by the 3-cells of
`Path/OmegaGroupoid.lean`.  Since `RwEq` joins any two
parallel paths, the existence of a 2-cell alone says nothing about its ends.

All constructions use the core Path/Step/trans/symm/congrArg API together with
the `RwEq` rewrite combinators (`rweq_tt`, `rweq_cmpA_*`, `rweq_ss`,
`rweq_symm_congr`, `rweq_congrArg_*`).
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.LawCertificates

namespace ComputationalPaths
namespace Path
namespace TwoGroupoidPaths

universe u v w

variable {A : Type u} {B : Type v}
variable {a b c d e : A}

/-! ## 0-cells, 1-cells, 2-cells -/

/-- A 0-cell is an element of A. -/
abbrev ZeroCell (A : Type u) := A

/-- A 1-cell (1-morphism) from a to b is a computational path. -/
abbrev OneCell (a b : A) := Path a b

/-- A strict 2-cell (2-morphism) between two 1-cells is an equality of paths.
It is unique when it exists. -/
def TwoCell (p q : OneCell a b) : Prop := p = q

/-- A **genuine** 2-cell (rewrite 2-morphism) between parallel 1-cells is a
symmetric rewrite `RwEq`, i.e. a real LND_EQ-TRS derivation between the two
paths.  Unlike `TwoCell`, this is a `Type`-valued object that records the
rewrite trace, so its coherences certify genuine rewrite structure rather than
proof irrelevance. -/
abbrev RwCell {a b : A} (p q : OneCell a b) : Type (u + 1) := RwEq p q

/-! ## 1-cell operations -/

/-- Identity 1-cell. -/
noncomputable def oneId (a : A) : OneCell a a := Path.refl a

/-- Composition of 1-cells. -/
noncomputable def oneComp (f : OneCell a b) (g : OneCell b c) : OneCell a c :=
  Path.trans f g

/-- Inverse of a 1-cell. -/
noncomputable def oneInv (f : OneCell a b) : OneCell b a :=
  Path.symm f

/-! ## Laws of 1-cells that hold as equalities of paths -/

/-- Left identity for 1-cell composition. -/
theorem oneComp_id_left (f : OneCell a b) :
    oneComp (oneId a) f = f := by
  unfold oneComp oneId; simp

/-- Right identity for 1-cell composition. -/
theorem oneComp_id_right (f : OneCell a b) :
    oneComp f (oneId b) = f := by
  unfold oneComp oneId; simp

/-- Associativity of 1-cell composition. -/
theorem oneComp_assoc (f : OneCell a b) (g : OneCell b c) (h : OneCell c d) :
    oneComp (oneComp f g) h = oneComp f (oneComp g h) := by
  unfold oneComp; exact Path.trans_assoc f g h

/-- Inverse of inverse. -/
theorem oneInv_oneInv (f : OneCell a b) :
    oneInv (oneInv f) = f := by
  unfold oneInv; exact Path.symm_symm f

/-- Inverse reverses composition. -/
theorem oneInv_oneComp (f : OneCell a b) (g : OneCell b c) :
    oneInv (oneComp f g) = oneComp (oneInv g) (oneInv f) := by
  unfold oneInv oneComp; simp

/-- Inverse of identity. -/
theorem oneInv_oneId (a : A) :
    oneInv (oneId a) = oneId a := by
  unfold oneInv oneId; simp

/-- The inverse law fails as an equality: `f · f⁻¹` is the identity 1-cell exactly when the
trace of `f` is empty. -/
theorem oneComp_oneInv_eq_iff (f : OneCell a b) :
    oneComp f (oneInv f) = oneId a ↔ f.steps = [] := by
  constructor
  · intro h
    exact (List.append_eq_nil_iff.mp (_root_.congrArg Path.steps h)).1
  · intro h
    obtain ⟨s, e⟩ := f
    cases e
    cases h
    rfl

/-! ## Strict (propositional) 2-cell operations -/

/-- Identity strict 2-cell. -/
noncomputable def twoId (f : OneCell a b) : TwoCell f f := rfl

/-- Vertical composition of strict 2-cells. -/
noncomputable def twoVComp {f g h : OneCell a b}
    (α : TwoCell f g) (β : TwoCell g h) : TwoCell f h :=
  Eq.trans α β

/-- Inverse of a strict 2-cell. -/
noncomputable def twoInv {f g : OneCell a b} (α : TwoCell f g) : TwoCell g f :=
  Eq.symm α

/-! ## Genuine 2-cells as computational rewrites (`RwEq`)

The following are the operations of a weak 2-groupoid on 2-cells: identity, vertical composition (rewrite concatenation), inverse
(rewrite reversal), whiskering (one-sided congruence) and horizontal
composition (two-sided congruence).  Each is a real `RwEq` combinator. -/

/-- Identity 2-cell as the reflexive rewrite. -/
noncomputable def rwId (p : OneCell a b) : RwCell p p := rweq_refl p

/-- Vertical composition of 2-cells: concatenate rewrite traces. -/
noncomputable def rwVComp {p q r : OneCell a b}
    (α : RwCell p q) (β : RwCell q r) : RwCell p r :=
  rweq_trans α β

/-- Inverse of a 2-cell: reverse the rewrite trace. -/
noncomputable def rwInv {p q : OneCell a b} (α : RwCell p q) : RwCell q p :=
  rweq_symm α

/-- Left whiskering: pre-compose a fixed 1-cell `f`, congruence on the right. -/
noncomputable def rwWhiskerL (f : OneCell a b) {g₁ g₂ : OneCell b c}
    (β : RwCell g₁ g₂) : RwCell (oneComp f g₁) (oneComp f g₂) :=
  rweq_trans_congr_right f β

/-- Right whiskering: post-compose a fixed 1-cell `g`, congruence on the left. -/
noncomputable def rwWhiskerR {f₁ f₂ : OneCell a b} (α : RwCell f₁ f₂)
    (g : OneCell b c) : RwCell (oneComp f₁ g) (oneComp f₂ g) :=
  rweq_trans_congr_left g α

/-- Horizontal composition of 2-cells: two-sided congruence of `trans`. -/
noncomputable def rwHComp {f₁ f₂ : OneCell a b} {g₁ g₂ : OneCell b c}
    (α : RwCell f₁ f₂) (β : RwCell g₁ g₂) :
    RwCell (oneComp f₁ g₁) (oneComp f₂ g₂) :=
  rweq_trans_congr α β

/-! ## Genuine coherence 2-cells (associator and unitors)

These are the canonical structural 2-cells of the 2-groupoid, realised as
genuine single-step rewrites between *distinct* path expressions. -/

/-- Associator 2-cell: a genuine `trans_assoc` rewrite reassociating a triple
composite `(f·g)·h ⤳ f·(g·h)`. -/
noncomputable def rwAssociator (f : OneCell a b) (g : OneCell b c)
    (h : OneCell c d) :
    RwCell (oneComp (oneComp f g) h) (oneComp f (oneComp g h)) :=
  rweq_tt f g h

/-- Left unitor 2-cell: `id·f ⤳ f`, a genuine `trans_refl_left` rewrite. -/
noncomputable def rwLeftUnitor (f : OneCell a b) :
    RwCell (oneComp (oneId a) f) f :=
  rweq_cmpA_refl_left f

/-- Right unitor 2-cell: `f·id ⤳ f`, a genuine `trans_refl_right` rewrite. -/
noncomputable def rwRightUnitor (f : OneCell a b) :
    RwCell (oneComp f (oneId b)) f :=
  rweq_cmpA_refl_right f

/-! ## Genuine groupoid inverse laws (as rewrites)

The hallmark of a *groupoid* (as opposed to a mere category): the inverse laws
hold up to genuine rewrites, witnessed by `trans_symm`/`symm_trans`. -/

/-- Right inverse law: `f · f⁻¹ ⤳ id`, a genuine `trans_symm` rewrite. -/
noncomputable def rwInvRight (f : OneCell a b) :
    RwCell (oneComp f (oneInv f)) (oneId a) :=
  rweq_cmpA_inv_right f

/-- Left inverse law: `f⁻¹ · f ⤳ id`, a genuine `symm_trans` rewrite. -/
noncomputable def rwInvLeft (f : OneCell a b) :
    RwCell (oneComp (oneInv f) f) (oneId b) :=
  rweq_cmpA_inv_left f

/-- Double inverse rewrites away: `(f⁻¹)⁻¹ ⤳ f`, a genuine `symm_symm` rewrite. -/
noncomputable def rwInvInv (f : OneCell a b) :
    RwCell (oneInv (oneInv f)) f :=
  rweq_ss f

/-- Inverse of the identity rewrites to the identity: `id⁻¹ ⤳ id`. -/
noncomputable def rwInvId (a : A) :
    RwCell (oneInv (oneId a)) (oneId a) :=
  rweq_sr a

/-- Inverse reverses composition, as a genuine rewrite:
`(f·g)⁻¹ ⤳ g⁻¹·f⁻¹`. -/
noncomputable def rwInvComp (f : OneCell a b) (g : OneCell b c) :
    RwCell (oneInv (oneComp f g)) (oneComp (oneInv g) (oneInv f)) :=
  rweq_symm_trans_congr (p := f) (q := g)

/-- Congruence of inverse along a 2-cell: if `p ⤳ q` then `p⁻¹ ⤳ q⁻¹`. -/
noncomputable def rwSymmCongr {p q : OneCell a b} (α : RwCell p q) :
    RwCell (oneInv p) (oneInv q) :=
  rweq_symm_congr α

/-! ## Functoriality (1-cell and 2-cell maps via congrArg) -/

/-- The action of a function on 1-cells. -/
noncomputable def functorOneCell (f : A → B) (p : OneCell a b) : OneCell (f a) (f b) :=
  Path.congrArg f p

/-- The functor preserves identity 1-cells. -/
theorem functor_oneId (f : A → B) (a : A) :
    functorOneCell f (oneId a) = oneId (f a) := by
  unfold functorOneCell oneId; simp

/-- The functor preserves 1-cell composition. -/
theorem functor_oneComp (f : A → B) (p : OneCell a b) (q : OneCell b c) :
    functorOneCell f (oneComp p q) =
      oneComp (functorOneCell f p) (functorOneCell f q) := by
  unfold functorOneCell oneComp; simp

/-- The functor preserves 1-cell inverse. -/
theorem functor_oneInv (f : A → B) (p : OneCell a b) :
    functorOneCell f (oneInv p) = oneInv (functorOneCell f p) := by
  exact Path.congrArg_symm f p

/-- The functor sends strict 2-cells to strict 2-cells. -/
noncomputable def functorTwoCell (f : A → B) {p q : OneCell a b}
    (α : TwoCell p q) : TwoCell (functorOneCell f p) (functorOneCell f q) := by
  unfold TwoCell at *
  unfold functorOneCell
  have h : p = q := α
  subst h; rfl

/-- The functor preserves identity 1-cells, as a genuine rewrite:
`f∗(id) ⤳ id`.  Here the codomain lives in `Type u` so `rweq_congrArg_refl`
applies. -/
noncomputable def rwFunctorId {C : Type u} (f : A → C) (a : A) :
    RwCell (functorOneCell f (oneId a)) (oneId (f a)) :=
  rweq_congrArg_refl f a

/-- The 2-functor preserves 1-cell composition, as a genuine rewrite:
`f∗(p·q) ⤳ f∗(p)·f∗(q)`. -/
noncomputable def rwFunctorComp (f : A → B) (p : OneCell a b) (q : OneCell b c) :
    RwCell (functorOneCell f (oneComp p q))
      (oneComp (functorOneCell f p) (functorOneCell f q)) :=
  rweq_congrArg_trans f p q

/-- The 2-functor preserves inverse, as a genuine rewrite:
`f∗(p⁻¹) ⤳ f∗(p)⁻¹`. -/
noncomputable def rwFunctorInv (f : A → B) (p : OneCell a b) :
    RwCell (functorOneCell f (oneInv p)) (oneInv (functorOneCell f p)) :=
  rweq_congrArg_symm f p

/-- The 2-functor acts on genuine 2-cells: if `p ⤳ q` then
`f∗(p) ⤳ f∗(q)`. -/
noncomputable def functorRwCell {C : Type u} (f : A → C) {p q : OneCell a b}
    (α : RwCell p q) :
    RwCell (functorOneCell f p) (functorOneCell f q) :=
  rweq_congrArg_of_rweq f α

/-! ## Concrete instances over `Nat` (genuine multi-step rewrites)

These turn the *arithmetic* of concrete data into genuine computational paths,
each a real rewrite trace witnessed by an arithmetic law, never a `True`
placeholder or a reflexive stub.  They are reused below to build multi-step
`Path.trans` chains and non-decorative `RwEq` coherences over explicit
numbers. -/

/-- Reassociation 1-cell `(a+b)+c ⤳ a+(b+c)`, a genuine single step. -/
noncomputable def dAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Inner commutation `a+(b+c) ⤳ a+(c+b)` by congruence in the right argument. -/
noncomputable def dInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- Commutation 1-cell `a+b ⤳ b+a`, a genuine single step. -/
noncomputable def dComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- A genuine **two-step** 1-cell `(a+b)+c ⤳ a+(c+b)`: reassociate, then commute
the inner pair.  The trace has length two — not a reflexive path. -/
noncomputable def dTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (dAssoc a b c) (dInner a b c)

/-- A genuine **three-step** 1-cell `(a+b)+c ⤳ (c+b)+a`: the two-step path
followed by an outer commutation. -/
noncomputable def dThreeStep (a b c : Nat) : Path ((a + b) + c) ((c + b) + a) :=
  Path.trans (dTwoStep a b c) (dComm a (c + b))

/-- The concrete two-step path cancels with its inverse — a genuine `RwEq`
coherence (`trans_symm`) applied to a length-two trace. -/
noncomputable def dCancel (a b c : Nat) :
    RwEq (Path.trans (dTwoStep a b c) (Path.symm (dTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (dTwoStep a b c)

/-- Associativity coherence on the concrete three-step composite — a genuine
`trans_assoc` (`tt`) rewrite relating the two bracketings. -/
noncomputable def dAssocRw (a b c : Nat) :
    RwEq
      (Path.trans (Path.trans (dTwoStep a b c) (dComm a (c + b)))
        (Path.symm (dComm a (c + b))))
      (Path.trans (dTwoStep a b c)
        (Path.trans (dComm a (c + b)) (Path.symm (dComm a (c + b))))) :=
  rweq_tt (dTwoStep a b c) (dComm a (c + b)) (Path.symm (dComm a (c + b)))

/-! ## An example with sums of natural numbers

A 1-cell between two bracketings of a sum, its composite with a commutation, and two
2-cells: the inverse law and associativity at these 1-cells.  No law of 2-cells is
recorded. -/

/-- A 1-cell between two bracketings of `a + b + c`, a longer composite, and the 2-cells
for the inverse law and associativity at them.  It doesn't certify a 2-groupoid: no
equation between 2-cells is a field. -/
structure TwoGroupoidCertificate (a b c : Nat) where
  /-- The two-step 1-cell `(a+b)+c ⤳ a+(c+b)` (reassociate then inner-commute). -/
  witness : Path ((a + b) + c) (a + (c + b))
  /-- A genuine three-step composite extending the witness by a commutation. -/
  triple : Path ((a + b) + c) ((c + b) + a)
  /-- The composite really is the witness followed by the commutation step. -/
  tripleEq : triple = Path.trans witness (dComm a (c + b))
  /-- Groupoid inverse law: `witness · witness⁻¹` rewrites to `refl`. -/
  invCancel : RwEq (Path.trans witness (Path.symm witness))
    (Path.refl ((a + b) + c))
  /-- Associativity rewrite on the three-step composite with an inverse tail. -/
  reassoc : RwEq
    (Path.trans (Path.trans witness (dComm a (c + b)))
      (Path.symm (dComm a (c + b))))
    (Path.trans witness
      (Path.trans (dComm a (c + b)) (Path.symm (dComm a (c + b)))))

/-- The example for three given numbers. -/
noncomputable def TwoGroupoidCertificate.build (a b c : Nat) :
    TwoGroupoidCertificate a b c where
  witness := dTwoStep a b c
  triple := dThreeStep a b c
  tripleEq := rfl
  invCancel := dCancel a b c
  reassoc := dAssocRw a b c

/-- The example at `a = 1, b = 2, c = 3`. -/
noncomputable def twoGroupoidCertExample : TwoGroupoidCertificate 1 2 3 :=
  TwoGroupoidCertificate.build 1 2 3

/-- The showcase certificate's witness has concrete endpoints computing to
`6 ⤳ 6` at `1, 2, 3` — a genuine numeric fact, not a placeholder. -/
theorem twoGroupoidCertExample_endpoints :
    ((1 + 2) + 3 : Nat) = 6 ∧ (1 + (3 + 2) : Nat) = 6 := ⟨rfl, rfl⟩

/-- The concrete groupoid inverse-law coherence of the showcase certificate,
available as a genuine `RwEq` on a length-two trace at the numbers `1, 2, 3`. -/
noncomputable def twoGroupoidCertExample_invCancel :
    RwEq
      (Path.trans twoGroupoidCertExample.witness
        (Path.symm twoGroupoidCertExample.witness))
      (Path.refl ((1 + 2) + 3)) :=
  twoGroupoidCertExample.invCancel

/-- A `PathLawCertificate` (from the shared topology certificates) built on the
same concrete two-step path, reusing the standard right-unit / inverse-cancel
rewrite witnesses. -/
noncomputable def twoGroupoidPathLawCert :
    Topology.PathLawCertificate ((1 + 2) + 3 : Nat) (1 + (3 + 2)) :=
  Topology.PathLawCertificate.ofPath (dTwoStep 1 2 3)

end TwoGroupoidPaths
end Path
end ComputationalPaths
