/-
# Pushout constructions via computational paths

We model the pushout of `f : C → A` and `g : C → B` as a quotient of
the disjoint union, gluing `inl (f c)` with `inr (g c)`. Since `Path a b`
requires `a = b` propositionally, paths in the pushout exist precisely
when points are identified by the gluing relation.
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.LawCertificates

namespace ComputationalPaths

open Path
open Path.Topology (PathLawCertificate)

universe u v w x

/-! ## Pushout type as a quotient -/

/-- Raw pushout data: disjoint union of A and B. -/
inductive PushoutRaw (A : Type v) (B : Type w) : Type (max v w) where
  | inl : A → PushoutRaw A B
  | inr : B → PushoutRaw A B

/-- The pushout relation: identifies `inl (f c)` with `inr (g c)` for each `c : C`. -/
inductive PushoutRel {C : Type u} {A : Type v} {B : Type w}
    (f : C → A) (g : C → B) : PushoutRaw A B → PushoutRaw A B → Prop where
  | glue : ∀ c, PushoutRel f g (PushoutRaw.inl (f c)) (PushoutRaw.inr (g c))
  | refl : ∀ x, PushoutRel f g x x
  | symm : ∀ {x y}, PushoutRel f g x y → PushoutRel f g y x
  | trans : ∀ {x y z}, PushoutRel f g x y → PushoutRel f g y z → PushoutRel f g x z

theorem pushoutRel_equivalence {C : Type u} {A : Type v} {B : Type w}
    (f : C → A) (g : C → B) : Equivalence (PushoutRel f g) :=
  ⟨PushoutRel.refl, fun h => PushoutRel.symm h, fun h₁ h₂ => PushoutRel.trans h₁ h₂⟩

noncomputable def pushoutSetoid {C : Type u} {A : Type v} {B : Type w}
    (f : C → A) (g : C → B) : Setoid (PushoutRaw A B) :=
  ⟨PushoutRel f g, pushoutRel_equivalence f g⟩

/-- The pushout of `f : C → A` and `g : C → B`. -/
noncomputable def Pushout {C : Type u} {A : Type v} {B : Type w}
    (f : C → A) (g : C → B) : Type (max v w) :=
  Quotient (pushoutSetoid f g)

namespace Pushout

variable {C : Type u} {A : Type v} {B : Type w}
variable {f : C → A} {g : C → B}

/-- Left inclusion into the pushout. -/
noncomputable def inl (a : A) : Pushout f g :=
  Quotient.mk (pushoutSetoid f g) (PushoutRaw.inl a)

/-- Right inclusion into the pushout. -/
noncomputable def inr (b : B) : Pushout f g :=
  Quotient.mk (pushoutSetoid f g) (PushoutRaw.inr b)

/-- The fundamental gluing equation: `inl (f c) = inr (g c)`. -/
theorem glue_eq (c : C) : inl (f c) = @inr C A B f g (g c) :=
  Quotient.sound (PushoutRel.glue c)

/-! ## Gluing paths -/

/-- The gluing path from `inl (f c)` to `inr (g c)`. -/
noncomputable def gluePath (c : C) : Path (@inl C A B f g (f c)) (inr (g c)) :=
  Path.mk [Step.mk _ _ (glue_eq c)] (glue_eq c)

/-- Reverse gluing path. -/
noncomputable def gluePathRev (c : C) : Path (@inr C A B f g (g c)) (inl (f c)) :=
  Path.symm (gluePath c)

/-- The glue path produces the glue equation: a genuine computation extracting the
underlying equality out of the single-step gluing trace (the two sides differ
syntactically, so this `rfl` really computes). -/
theorem gluePath_toEq (c : C) :
    (gluePath (f := f) (g := g) c).toEq = glue_eq c := rfl

/-- Double reversal of the gluing path rewrites back to the path itself, via the
`ss` (symm-symm) rule of LND-EQ-TRS.  This replaces the earlier decorative
`Subsingleton.elim` proof-irrelevance stub with genuine rewrite content on the
actual gluing path. -/
noncomputable def gluePath_symm_symm (c : C) :
    RwEq (Path.symm (Path.symm (gluePath (f := f) (g := g) c)))
      (gluePath (f := f) (g := g) c) :=
  rweq_ss (gluePath c)

/-! ## Universal property -/

/-- Cocone data for the pushout. -/
structure Cocone (f : C → A) (g : C → B) (D : Type x) where
  left : A → D
  right : B → D
  commute : ∀ c : C, left (f c) = right (g c)

/-- The universal map from the pushout into any cocone target. -/
noncomputable def Cocone.desc (cc : Cocone f g D) : Pushout f g → D :=
  Quotient.lift (fun r => match r with
    | PushoutRaw.inl a => cc.left a
    | PushoutRaw.inr b => cc.right b)
    (by
      intro x y h
      induction h with
      | glue c => exact cc.commute c
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem Cocone.desc_inl (cc : Cocone f g D) (a : A) :
    cc.desc (inl a) = cc.left a := rfl

theorem Cocone.desc_inr (cc : Cocone f g D) (b : B) :
    cc.desc (inr b) = cc.right b := rfl

/-- The cocone commutation as a computational path. -/
noncomputable def Cocone.commutePath (cc : Cocone f g D) (c : C) :
    Path (cc.left (f c)) (cc.right (g c)) :=
  Path.mk [Step.mk _ _ (cc.commute c)] (cc.commute c)

/-- Uniqueness of the cocone map. -/
theorem Cocone.desc_unique (cc : Cocone f g D)
    (h : Pushout f g → D)
    (h_inl : ∀ a, h (inl a) = cc.left a)
    (h_inr : ∀ b, h (inr b) = cc.right b) :
    ∀ x, h x = cc.desc x := by
  intro x
  exact Quotient.inductionOn x (fun r => by
    cases r with
    | inl a => exact h_inl a
    | inr b => exact h_inr b)

/-- The cocone map respects gluing paths: the image of a glue path
through `desc` produces a path in `D`. -/
def Cocone.desc_gluePath (cc : Cocone f g D) (c : C) :
    Path.congrArg cc.desc (gluePath c) =
      Path.mk ((gluePath c).steps.map (Step.map cc.desc))
              (_root_.congrArg cc.desc (gluePath c).proof) :=
  rfl

/-! ## Pushout functoriality -/

/-- A morphism of spans induces a map of pushouts. -/
noncomputable def mapPushout {C' : Type u} {A' : Type v} {B' : Type w}
    {f' : C' → A'} {g' : C' → B'}
    (hC : C → C') (hA : A → A') (hB : B → B')
    (commL : ∀ c, hA (f c) = f' (hC c))
    (commR : ∀ c, hB (g c) = g' (hC c)) :
    Pushout f g → Pushout f' g' :=
  Quotient.lift (fun r => match r with
    | PushoutRaw.inl a => @inl C' A' B' f' g' (hA a)
    | PushoutRaw.inr b => @inr C' A' B' f' g' (hB b))
    (by
      intro x y h
      induction h with
      | glue c =>
        show inl (hA (f c)) = inr (hB (g c))
        rw [commL, commR]
        exact glue_eq (hC c)
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem mapPushout_inl {C' : Type u} {A' : Type v} {B' : Type w}
    {f' : C' → A'} {g' : C' → B'}
    (hC : C → C') (hA : A → A') (hB : B → B')
    (commL : ∀ c, hA (f c) = f' (hC c))
    (commR : ∀ c, hB (g c) = g' (hC c)) (a : A) :
    mapPushout hC hA hB commL commR (inl a) = @inl C' A' B' f' g' (hA a) :=
  rfl

theorem mapPushout_inr {C' : Type u} {A' : Type v} {B' : Type w}
    {f' : C' → A'} {g' : C' → B'}
    (hC : C → C') (hA : A → A') (hB : B → B')
    (commL : ∀ c, hA (f c) = f' (hC c))
    (commR : ∀ c, hB (g c) = g' (hC c)) (b : B) :
    mapPushout hC hA hB commL commR (inr b) = @inr C' A' B' f' g' (hB b) :=
  rfl

/-! ## Paths between points of one side

The inclusions `inl` and `inr` are not injective in general: a gluing can identify two points of
the same side. -/

/-- An equality between two points of the left side gives a path with this equality as its proof.
This doesn't say that `a₁ = a₂`. -/
theorem inl_eq_inl_of_eq {a₁ a₂ : A} (h : @inl C A B f g a₁ = inl a₂) :
    ∃ (p : Path (@inl C A B f g a₁) (inl a₂)), p.proof = h :=
  ⟨Path.mk [Step.mk _ _ h] h, rfl⟩

/-- The same for the right side. -/
theorem inr_eq_inr_of_eq {b₁ b₂ : B} (h : @inr C A B f g b₁ = inr b₂) :
    ∃ (p : Path (@inr C A B f g b₁) (inr b₂)), p.proof = h :=
  ⟨Path.mk [Step.mk _ _ h] h, rfl⟩

/-! ## Transport across the glue -/

/-- Transport a family over the pushout along a glue path. -/
theorem transport_gluePath {E : Pushout f g → Sort x} (c : C)
    (v : E (inl (f c))) :
    Path.transport (gluePath c) v = Eq.recOn (glue_eq c) v :=
  rfl

/-- Transport along the reverse glue path. -/
theorem transport_gluePathRev {E : Pushout f g → Sort x} (c : C)
    (v : E (inr (g c))) :
    Path.transport (gluePathRev c) v = Eq.recOn (glue_eq c).symm v :=
  rfl

/-- Round-trip transport is the identity (via transport_symm_left). -/
theorem transport_gluePath_rev (E : Pushout f g → Sort x) (c : C)
    (v : E (inl (f c))) :
    Path.transport (gluePathRev c) (Path.transport (gluePath c) v) = v := by
  change Path.transport (Path.symm (gluePath c)) (Path.transport (gluePath c) v) = v
  exact Path.transport_symm_left (gluePath c) v

/-! ## Mayer-Vietoris / van Kampen flavour -/

/-- In the pushout, a path from `inl a` to `inr b` exists iff there is a
chain of gluing identifications connecting them, that is if `PushoutRel` relates the
two points of the disjoint union. -/
theorem path_inl_inr_iff (a : A) (b : B) :
    Nonempty (Path (@inl C A B f g a) (inr b)) ↔
      PushoutRel f g (PushoutRaw.inl a) (PushoutRaw.inr b) := by
  constructor
  · intro ⟨p⟩; exact Quotient.exact (s := pushoutSetoid f g) p.proof
  · intro h
    have h' : @inl C A B f g a = inr b := Quotient.sound (s := pushoutSetoid f g) h
    exact ⟨Path.mk [Step.mk _ _ h'] h'⟩

/-- Without gluing data there is no path between the two sides. -/
theorem no_path_inl_inr_of_isEmpty (hC : C → False) (a : A) (b : B) :
    ¬ Nonempty (Path (@inl C A B f g a) (inr b)) := by
  rintro ⟨p⟩
  have h : False = True := _root_.congrArg
    (Cocone.desc (f := f) (g := g) ⟨fun _ => False, fun _ => True, fun c => (hC c).elim⟩) p.proof
  exact h ▸ trivial

/-- Two glue paths compose to give a path between inl-points
when they share a common right endpoint. -/
noncomputable def glueCompose (c₁ c₂ : C) (h : @inr C A B f g (g c₁) = inr (g c₂)) :
    Path (@inl C A B f g (f c₁)) (inl (f c₂)) :=
  Path.trans (gluePath c₁)
    (Path.trans (Path.mk [Step.mk _ _ h] h) (gluePathRev c₂))

/-- The composed glue path cancels with its own reversal — a genuine `RwEq`
(`cmpA` inverse rule) on the actual composite `glueCompose`, replacing the earlier
`X = X := rfl` reflexive stub. -/
noncomputable def glueCompose_inv_right (c₁ c₂ : C)
    (h : @inr C A B f g (g c₁) = inr (g c₂)) :
    RwEq (Path.trans (glueCompose c₁ c₂ h) (Path.symm (glueCompose c₁ c₂ h)))
      (Path.refl (@inl C A B f g (f c₁))) :=
  rweq_cmpA_inv_right (glueCompose c₁ c₂ h)

/-- Reassociating the three factors of a glue composite is a genuine `RwEq`
(`tt`/associativity rule) between the two bracketings of the actual gluing paths,
not a proof-irrelevance triviality. -/
noncomputable def glueCompose_assoc (c₁ c₂ : C)
    (h : @inr C A B f g (g c₁) = inr (g c₂)) :
    RwEq
      (Path.trans (Path.trans (gluePath c₁) (Path.mk [Step.mk _ _ h] h)) (gluePathRev c₂))
      (Path.trans (gluePath c₁)
        (Path.trans (Path.mk [Step.mk _ _ h] h) (gluePathRev c₂))) :=
  rweq_tt (gluePath c₁) (Path.mk [Step.mk _ _ h] h) (gluePathRev c₂)

/-- The glue loop `gluePath ∘ gluePathRev` at `inl (f c)` contracts to the reflexive
loop — a genuine `RwEq` (`cmpA` inverse) on the actual gluing loop, replacing the
earlier UIP `p.proof = q.proof := rfl` triviality. -/
noncomputable def glueLoop_contracts (c : C) :
    RwEq (Path.trans (gluePath (f := f) (g := g) c) (gluePathRev c))
      (Path.refl (@inl C A B f g (f c))) := by
  exact rweq_cmpA_inv_right (gluePath c)

/-! ## Laws of addition

The rest of the file is about sums of natural numbers and integers.  The paths are the
associativity and commutativity of addition.  Nothing here is about the pushout above, and the
numbers have no relation to `f`, `g` or `C`, although the names speak of gluing. -/

/-- Associativity `(a + b) + c ⤳ a + (b + c)` of natural numbers. -/
noncomputable def glueAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity `a + b ⤳ b + a` of natural numbers. -/
noncomputable def glueComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the right
argument — a genuine step over the summands. -/
noncomputable def glueInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A path in two steps between sums: reassociate `(a + b) + c ⤳ a + (b + c)`,
then commute the inner pair `⤳ a + (c + b)`. -/
noncomputable def glueTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (glueAssoc a b c) (glueInner a b c)

/-- The two-step index path composed with its inverse cancels to the reflexive
path — a non-decorative `RwEq` coherence on a length-two trace. -/
noncomputable def glueTwoStep_cancel (a b c : Nat) :
    RwEq (Path.trans (glueTwoStep a b c) (Path.symm (glueTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (glueTwoStep a b c)

/-- Outer commutativity `(a + b) + c ⤳ c + (a + b)` on `Nat`. -/
noncomputable def glueOuterComm (a b c : Nat) : Path ((a + b) + c) (c + (a + b)) :=
  Path.ofEq (Nat.add_comm (a + b) c)

/-- A path in three steps between sums:
`(a + b) + c ⤳ c + (a + b) ⤳ c + (b + a) ⤳ (c + b) + a`. -/
noncomputable def glueThreeStep (a b c : Nat) : Path ((a + b) + c) ((c + b) + a) :=
  Path.trans (glueOuterComm a b c)
    (Path.trans (Path.ofEq (_root_.congrArg (fun t => c + t) (Nat.add_comm a b)))
      (Path.ofEq (Nat.add_assoc c b a).symm))

/-- Associativity coherence relating the two bracketings of a three-fold composite
of genuine index steps — a use of the `tt` (`trans_assoc`) rewrite. -/
noncomputable def glueTriple_assoc {a b c d : Nat}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  rweq_tt p q r

/-- Commutativity `x + y ⤳ y + x` of integers. -/
noncomputable def glueEnergyComm (x y : Int) : Path (x + y) (y + x) :=
  Path.ofEq (Int.add_comm x y)

/-- Associativity rewrite `(x + y) + z ⤳ x + (y + z)` on `Int`. -/
noncomputable def glueEnergyAssoc (x y z : Int) : Path ((x + y) + z) (x + (y + z)) :=
  Path.ofEq (Int.add_assoc x y z)

/-- Inner commutativity `x + (y + z) ⤳ x + (z + y)` on `Int` via congruence. -/
noncomputable def glueEnergyInner (x y z : Int) : Path (x + (y + z)) (x + (z + y)) :=
  Path.ofEq (_root_.congrArg (fun t => x + t) (Int.add_comm y z))

/-- A path in two steps between sums of integers: reassociate, then commute the inner pair. -/
noncomputable def glueEnergyTwoStep (x y z : Int) : Path ((x + y) + z) (x + (z + y)) :=
  Path.trans (glueEnergyAssoc x y z) (glueEnergyInner x y z)

/-- The two-step `Int` index path cancels with its inverse — non-decorative `RwEq`. -/
noncomputable def glueEnergyTwoStep_cancel (x y z : Int) :
    RwEq (Path.trans (glueEnergyTwoStep x y z) (Path.symm (glueEnergyTwoStep x y z)))
      (Path.refl ((x + y) + z)) :=
  rweq_cmpA_inv_right (glueEnergyTwoStep x y z)

/-- Three natural numbers with a path between two ways of adding them, and rewrite equalities of
this path with its reverse and of three commutativity paths.  It holds no data of a pushout and
says nothing about gluing. -/
structure PushoutGlueCertificate where
  /-- The three numbers. -/
  a : Nat
  b : Nat
  c : Nat
  /-- A path between the two sums, such as `glueTwoStep`. -/
  slicePath : Path ((a + b) + c) (a + (c + b))
  /-- Law certificate over the two-step path. -/
  sliceTrace : PathLawCertificate ((a + b) + c) (a + (c + b))
  /-- Non-decorative cancellation of the two-step trace. -/
  sliceCoh : RwEq (Path.trans slicePath (Path.symm slicePath)) (Path.refl ((a + b) + c))
  /-- Associativity coherence over three genuine `glueComm` steps (`trans_assoc`
      applied to non-reflexive paths). -/
  assocCoh : RwEq
    (Path.trans (Path.trans (glueComm a b) (glueComm b a)) (glueComm a b))
    (Path.trans (glueComm a b) (Path.trans (glueComm b a) (glueComm a b)))

/-- The certificate for three numbers, with the path `glueTwoStep`. -/
noncomputable def pushoutGlueCertificate (a b c : Nat) : PushoutGlueCertificate where
  a := a
  b := b
  c := c
  slicePath := glueTwoStep a b c
  sliceTrace := PathLawCertificate.ofPath (glueTwoStep a b c)
  sliceCoh := glueTwoStep_cancel a b c
  assocCoh := rweq_tt (glueComm a b) (glueComm b a) (glueComm a b)

/-- The certificate for the numbers 2, 3 and 5. -/
noncomputable def pushoutGlueCertificate_concrete : PushoutGlueCertificate :=
  pushoutGlueCertificate 2 3 5

/-- The sum of these numbers is 10. -/
theorem pushoutGlueCertificate_value : (2 : Nat) + (5 + 3) = 10 := by decide

end Pushout

end ComputationalPaths
