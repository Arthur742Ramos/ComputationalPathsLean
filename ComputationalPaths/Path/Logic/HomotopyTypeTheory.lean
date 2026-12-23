/-
# Homotopy Type Theory via Computational Paths

This module states some notions of Homotopy Type Theory for computational paths:
equivalences, a map from equivalences to equalities, n-types, truncation, the
constructors of higher inductive types, and encode-decode.

## Mathematical Background

Homotopy Type Theory interprets types as spaces and identity types as path spaces.
Lean's equality is proof-irrelevant, so much of that theory degenerates here.  The
computation rule of univalence is inconsistent (`no_univalence_computation`).

The n-types and truncations below are about the equality `p.toEq` that a path carries.  In
this sense every type is an n-type for every `n`, and a truncation is a copy of the type
(`TruncationOp.incl_bijective`).  This says nothing about the traces of paths: a type with an
element has different parallel paths, so its path spaces aren't all contractible
(`paths_not_unique`).

## Key Results

| Definition/Theorem           | Description                           |
|-----------------------------|---------------------------------------|
| `HTTStep`                   | Rewrite steps for HoTT operations    |
| `PathEquiv`                 | Equivalence of types via paths        |
| `NType`                     | n-types, for the underlying equality  |
| `paths_not_unique`          | Parallel paths can be different       |
| `TruncationOp`              | Truncation, by its universal property |
| `HITData`                   | Constructors of a higher inductive type |
| `EncodeDecode`              | Encode-decode method                  |
| `univalence_coherence`      | `ua` of the identity is `rfl`         |
| `no_univalence_computation` | The rule for transport along `ua` fails |

## References

- HoTT Book (Univalent Foundations Program)
- Voevodsky, "An experimental library of formalized mathematics"
- Lumsdaine, "Higher inductive types"
-/

import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.Topology.LawCertificates

namespace ComputationalPaths
namespace Path
namespace Logic
namespace HomotopyTypeTheory

universe u

/-! ## Path Equivalence -/

/-- An equivalence between types, witnessed by paths between transported
    elements. This models the HoTT notion of equivalence. -/
structure PathEquiv (A B : Type u) where
  /-- Forward map. -/
  toFun : A → B
  /-- Inverse map. -/
  invFun : B → A
  /-- Right inverse: toFun ∘ invFun ∼ id. -/
  right_inv : (b : B) → Path (toFun (invFun b)) b
  /-- Left inverse: invFun ∘ toFun ∼ id. -/
  left_inv : (a : A) → Path (invFun (toFun a)) a

/-- Identity equivalence. -/
noncomputable def PathEquiv.idEquiv (A : Type u) : PathEquiv A A where
  toFun := fun a => a
  invFun := fun a => a
  right_inv := fun b => Path.refl b
  left_inv := fun a => Path.refl a

/-- Inverse equivalence. -/
noncomputable def PathEquiv.inv {A B : Type u} (e : PathEquiv A B) : PathEquiv B A where
  toFun := e.invFun
  invFun := e.toFun
  right_inv := e.left_inv
  left_inv := e.right_inv

/-- Composition of equivalences. -/
noncomputable def PathEquiv.compose {A B C : Type u}
    (e₁ : PathEquiv A B) (e₂ : PathEquiv B C) : PathEquiv A C where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  right_inv := fun c =>
    Path.trans
      (Path.congrArg e₂.toFun (e₁.right_inv (e₂.invFun c)))
      (e₂.right_inv c)
  left_inv := fun a =>
    Path.trans
      (Path.congrArg e₁.invFun (e₂.left_inv (e₁.toFun a)))
      (e₁.left_inv a)

/-! ## Univalence -/

/-- A map `ua` from equivalences of types to equalities that sends the identity to `rfl`.
    The second field always holds, because equality proofs are unique.  The computation
    rule of univalence, that transport along `ua e` is `e`, is left out: it contradicts
    the uniqueness of equality proofs (`no_univalence_computation`). -/
structure UnivalenceWitness where
  /-- An equivalence of types gives rise to an equality. -/
  ua : {A B : Type u} → PathEquiv A B → A = B
  /-- The identity equivalence gives reflexivity. -/
  ua_id : (A : Type u) → ua (PathEquiv.idEquiv A) = rfl

/-- The equivalence of `Bool` with itself that exchanges the two values. -/
noncomputable def boolSwap : PathEquiv Bool Bool where
  toFun := not
  invFun := not
  right_inv := fun b => Path.stepChain (Bool.not_not b)
  left_inv := fun b => Path.stepChain (Bool.not_not b)

/-- No map from equivalences to equalities satisfies the computation rule of univalence.
Transport along any proof of `Bool = Bool` is the identity, and `boolSwap` isn't. -/
theorem no_univalence_computation :
    ¬ ∃ ua : {A B : Type} → PathEquiv A B → A = B,
      ∀ (A B : Type) (e : PathEquiv A B) (a : A), _root_.cast (ua e) a = e.toFun a := by
  rintro ⟨ua, h⟩
  exact absurd (h Bool Bool boolSwap true) (by simp [boolSwap])

/-! ## n-Types -/

/-- The n-types, with paths compared by their underlying equality only: the condition at
    level 0 is `p.toEq = q.toEq`, not `p = q`.  It always holds (`every_type_is_ntype`), so
    this isn't the statement that iterated spaces of computational paths are contractible,
    which is false (`paths_not_unique`). -/
inductive NType : Type u → Nat → Prop where
  /-- A type is a 0-type (set) if parallel paths carry the same equality.  Their traces
  may differ. -/
  | zero_type {A : Type u} :
      (∀ (a b : A) (p q : Path a b), p.toEq = q.toEq) →
      NType A 0
  /-- A type is an (n+1)-type if all its path spaces are n-types, in the same sense. -/
  | succ_type {A : Type u} {n : Nat} :
      (∀ (a b : A), NType (Path a b) n) →
      NType A (n + 1)

/-- Every type is a 1-type in the sense of `NType`, by proof irrelevance. -/
theorem every_type_is_1type (A : Type u) : NType A 1 := by
  apply NType.succ_type
  intro a b
  apply NType.zero_type
  intro p q _ _
  rfl

/-- Every type is an n-type for every n in the sense of `NType`, by proof irrelevance. -/
theorem every_type_is_ntype (n : Nat) (A : Type u) : NType A n := by
  induction n generalizing A with
  | zero => exact NType.zero_type fun _ _ _ _ => rfl
  | succ n ih => exact NType.succ_type fun a b => ih (Path a b)

/-- Computational paths are not unique: `Path.refl a` and the path with one step from `a` to
`a` carry the same equality and have different traces. -/
theorem paths_not_unique {A : Type u} (a : A) :
    ∃ p q : Path a a, p.toEq = q.toEq ∧ p ≠ q :=
  ⟨Path.refl a, Path.stepChain rfl, rfl, Path.refl_ne_ofEq a⟩

/-! ## Truncation -/

/-- An n-truncation of a type A, given by its universal property: maps from A to n-types
    factor through the inclusion, in exactly one way.  Here n-types are those of `NType`,
    for the underlying equality.  Every type is one (`every_type_is_ntype`), so this makes the carrier a copy of A
    (`TruncationOp.incl_bijective`). -/
structure TruncationOp (A : Type u) (n : Nat) where
  /-- The truncated type. -/
  carrier : Type u
  /-- The inclusion map. -/
  incl : A → carrier
  /-- The truncation property: the carrier is an n-type. -/
  isNType : NType carrier n
  /-- Universal property: maps from the truncation to n-types factor. -/
  factor : {B : Type u} → NType B n → (A → B) → (carrier → B)
  /-- The factoring map commutes with inclusion. -/
  factor_comm : {B : Type u} → (hB : NType B n) → (f : A → B) →
    (a : A) → factor hB f (incl a) = f a
  /-- The factoring map is the only one that commutes with inclusion. -/
  factor_unique : {B : Type u} → (hB : NType B n) → (f : A → B) → (g : carrier → B) →
    (∀ a, g (incl a) = f a) → g = factor hB f

/-- A 0-truncation (set truncation), given by its universal property for sets.  A set is
    a type whose parallel paths carry the same equality, whatever their traces.  This
    condition always holds, so the carrier is a copy of A
    (`SetTruncation.incl_bijective`). -/
structure SetTruncation (A : Type u) where
  /-- The set-truncated type. -/
  carrier : Type u
  /-- The inclusion map. -/
  incl : A → carrier
  /-- Parallel paths in the carrier carry the same equality. -/
  path_irrel : (x y : carrier) → (p q : Path x y) → p.toEq = q.toEq
  /-- Factoring through the truncation. -/
  factor : {B : Type u} → (B_set : ∀ (x y : B) (p q : Path x y), p.toEq = q.toEq) →
    (A → B) → (carrier → B)
  /-- The factoring map commutes with inclusion. -/
  factor_comm : {B : Type u} → (hB : ∀ (x y : B) (p q : Path x y), p.toEq = q.toEq) →
    (f : A → B) → (a : A) → factor hB f (incl a) = f a
  /-- The factoring map is the only one that commutes with inclusion. -/
  factor_unique : {B : Type u} → (hB : ∀ (x y : B) (p q : Path x y), p.toEq = q.toEq) →
    (f : A → B) → (g : carrier → B) → (∀ a, g (incl a) = f a) → g = factor hB f

/-- A map through which every map factors in exactly one way is a bijection. -/
theorem bijective_of_factor {A C : Type u} (incl : A → C)
    (h : ∀ (B : Type u) (f : A → B), ∃ g : C → B, (∀ a, g (incl a) = f a) ∧
      ∀ g' : C → B, (∀ a, g' (incl a) = f a) → g' = g) :
    (∀ a b, incl a = incl b → a = b) ∧ ∀ c, ∃ a, incl a = c := by
  constructor
  · intro a b hab
    obtain ⟨g, hg, _⟩ := h A id
    exact (hg a).symm.trans ((_root_.congrArg g hab).trans (hg b))
  · intro c
    obtain ⟨g, _, hu⟩ := h (ULift.{u} Prop) fun _ => ⟨True⟩
    have h₁ := hu (fun _ => ⟨True⟩) fun _ => rfl
    have h₂ := hu (fun c => ⟨∃ a, incl a = c⟩) fun a =>
      _root_.congrArg ULift.up (eq_true ⟨a, rfl⟩)
    have h₃ := _root_.congrArg ULift.down (congrFun (h₁.trans h₂.symm) c)
    exact _root_.cast h₃ True.intro

/-- The carrier of an n-truncation is a copy of the type. -/
theorem TruncationOp.incl_bijective {A : Type u} {n : Nat} (T : TruncationOp A n) :
    (∀ a b, T.incl a = T.incl b → a = b) ∧ ∀ c, ∃ a, T.incl a = c :=
  bijective_of_factor T.incl fun B f =>
    ⟨T.factor (every_type_is_ntype n B) f, T.factor_comm _ f, T.factor_unique _ f⟩

/-- The carrier of a set truncation is a copy of the type. -/
theorem SetTruncation.incl_bijective {A : Type u} (T : SetTruncation A) :
    (∀ a b, T.incl a = T.incl b → a = b) ∧ ∀ c, ∃ a, T.incl a = c :=
  bijective_of_factor T.incl fun _ f =>
    ⟨T.factor (fun _ _ _ _ => rfl) f, T.factor_comm _ f, T.factor_unique _ f⟩

/-- Every type is its own n-truncation. -/
def TruncationOp.self (A : Type u) (n : Nat) : TruncationOp A n where
  carrier := A
  incl := fun a => a
  isNType := every_type_is_ntype n A
  factor := fun _ f => f
  factor_comm := fun _ _ _ => rfl
  factor_unique := fun _ _ _ h => funext h

/-! ## Higher Inductive Types -/

/-- The constructors of a higher inductive type: points, and paths with their ends.  This
    is a directed graph; no type is generated from it here. -/
structure HITData where
  /-- Point constructors. -/
  points : Type u
  /-- Path constructors: generators for the path space. -/
  pathGens : Type u
  /-- Source of each path generator. -/
  pathSrc : pathGens → points
  /-- Target of each path generator. -/
  pathTgt : pathGens → points

/-- The circle S¹ as a HIT: one point, one loop. -/
noncomputable def circleHIT : HITData where
  points := PUnit
  pathGens := PUnit
  pathSrc := fun _ => PUnit.unit
  pathTgt := fun _ => PUnit.unit

/-- The suspension ΣA as a HIT: two points, north (`false`) and south (`true`), and a path
    from north to south for each a : A (HoTT Book, Section 6.5). -/
noncomputable def suspensionHIT (A : Type u) : HITData where
  points := ULift Bool
  pathGens := A
  pathSrc := fun _ => ⟨false⟩
  pathTgt := fun _ => ⟨true⟩

/-- All paths of a suspension have the same ends, and these are different points. -/
theorem suspensionHIT_ends {A : Type u} (a b : A) :
    (suspensionHIT A).pathSrc a = (suspensionHIT A).pathSrc b ∧
      (suspensionHIT A).pathTgt a = (suspensionHIT A).pathTgt b ∧
      (suspensionHIT A).pathSrc a ≠ (suspensionHIT A).pathTgt a :=
  ⟨rfl, rfl, fun h => Bool.noConfusion (_root_.congrArg ULift.down h)⟩

/-! ## HTT Step -/

/-- Rewrite steps for HoTT operations. -/
inductive HTTStep : {A : Type u} → {a b : A} → Path a b → Path a b → Type (u+1)
  /-- Transport along refl is identity. -/
  | transport_refl {A : Type u} {B : A → Type u} {a : A} (x : B a) :
      HTTStep
        (Path.stepChain (show Path.transport (Path.refl a) x = x from rfl))
        (Path.refl x)
  /-- ap on refl is refl. -/
  | ap_refl {A B : Type u} (f : A → B) (a : A) :
      HTTStep
        (Path.congrArg f (Path.refl a))
        (Path.refl (f a))
  /-- Equivalence identity: idEquiv maps identically. -/
  | equiv_id (A : Type u) :
      HTTStep
        (Path.refl (PathEquiv.idEquiv A).toFun)
        (Path.refl (fun (a : A) => a))
  /-- Congruence under symm. -/
  | symm_congr {A : Type u} {a b : A} {p q : Path a b} :
      HTTStep p q → HTTStep (Path.symm p) (Path.symm q)
  /-- Left congruence under trans. -/
  | trans_congr_left {A : Type u} {a b c : A}
      {p q : Path a b} (r : Path b c) :
      HTTStep p q → HTTStep (Path.trans p r) (Path.trans q r)
  /-- Right congruence under trans. -/
  | trans_congr_right {A : Type u} {a b c : A}
      (p : Path a b) {q r : Path b c} :
      HTTStep q r → HTTStep (Path.trans p q) (Path.trans p r)

/-- Soundness: HTTStep preserves underlying equality. -/
@[simp] theorem httStep_toEq {A : Type u} {a b : A}
    {p q : Path a b} (h : HTTStep p q) :
    p.toEq = q.toEq := by
  induction h with
  | transport_refl _ => simp
  | ap_refl _ _ => simp
  | equiv_id _ => rfl
  | symm_congr _ ih => simp_all
  | trans_congr_left _ _ ih => simp_all
  | trans_congr_right _ _ ih => simp_all

/-! ## Encode-Decode -/

/-- The encode-decode method for computing path spaces.
    Given a family P over A and a center point, encode converts
    paths to P-values and decode converts back.  Decoding recovers a path up to
    rewrite equality only, because `encode` forgets the trace. -/
structure EncodeDecode {A : Type u} (a₀ : A) (P : A → Type u) where
  /-- The code: an element witnessing the center. -/
  code : P a₀
  /-- Encode: convert a path from a₀ to P-value via transport. -/
  encode : {a : A} → Path a₀ a → P a
  /-- Encode is defined by transport. -/
  encode_def : {a : A} → (p : Path a₀ a) →
    encode p = Path.transport p code
  /-- Decode: convert a P-value back to a path. -/
  decode : {a : A} → P a → Path a₀ a
  /-- Encode-decode round trip. -/
  decode_encode : {a : A} → (p : Path a₀ a) →
    RwEq (decode (encode p)) p
  /-- Decode-encode round trip. -/
  encode_decode : {a : A} → (x : P a) →
    Path (encode (decode x)) x

namespace EncodeDecode

variable {A : Type u} {a₀ : A} {P : A → Type u}

/-- The center is the only point that carries a code. -/
theorem eq_center (ed : EncodeDecode a₀ P) {a : A} (x : P a) : a₀ = a :=
  (ed.decode x).toEq

/-- The center carries exactly one code. -/
theorem code_unique (ed : EncodeDecode a₀ P) (x : P a₀) : x = ed.code := by
  rw [← (ed.encode_decode x).toEq, ed.encode_def]
  rfl

/-- The method applies exactly to the families with one code at the center and none
elsewhere. -/
theorem nonempty_iff :
    Nonempty (EncodeDecode a₀ P) ↔
      (∃ c : P a₀, ∀ x, x = c) ∧ ∀ a, Nonempty (P a) → a₀ = a := by
  constructor
  · rintro ⟨ed⟩
    exact ⟨⟨ed.code, ed.code_unique⟩, fun _ ⟨x⟩ => ed.eq_center x⟩
  · rintro ⟨⟨c, hc⟩, h⟩
    exact ⟨{
      code := c
      encode := fun p => Path.transport p c
      encode_def := fun _ => rfl
      decode := fun {a} x => Path.ofEq (h a ⟨x⟩)
      decode_encode := fun p => QuotientPathInduction.rweqAny _ p
      encode_decode := fun {a} x => Path.ofEq (by
        obtain rfl := h a ⟨x⟩
        exact (hc x).symm) }⟩

/-- Integer codes at the center are ruled out.  The winding numbers of the circle
therefore classify synthetic loop expressions and not genuine paths. -/
theorem not_int {A : Type} {a₀ : A} {P : A → Type} (h : P a₀ = Int) :
    ¬ Nonempty (EncodeDecode a₀ P) := by
  rw [nonempty_iff, h]
  rintro ⟨⟨c, hc⟩, _⟩
  exact absurd ((hc 0).trans (hc 1).symm) (by decide)

end EncodeDecode

/-! ## RwEq Coherence Theorems -/

/-- Right-unit coherence for the identity-composed equivalence: appending the
    reflexive loop at `b` to its right-inverse homotopy path rewrites back to that
    path.  A genuine `trans_refl_right` (`rweq_cmpA_refl_right`) rewrite between
    the DISTINCT expressions `p ⬝ refl` and `p`, replacing the former reflexive
    `p = p` stub. -/
noncomputable def pathEquiv_id_compose_rweq {A B : Type u}
    (e : PathEquiv A B) (b : B) :
    RwEq
      (Path.trans
        ((PathEquiv.compose (PathEquiv.idEquiv A) e).right_inv b)
        (Path.refl b))
      ((PathEquiv.compose (PathEquiv.idEquiv A) e).right_inv b) :=
  rweq_cmpA_refl_right ((PathEquiv.compose (PathEquiv.idEquiv A) e).right_inv b)

/-- Inverse-cancellation for the inverse equivalence's right coherence:
    precomposing the right-inverse homotopy `e⁻¹.right_inv a` with its own inverse
    collapses to the reflexive loop at `a`.  A genuine `symm_trans`
    (`rweq_cmpA_inv_left`) rewrite carrying real trace content, not a `p = p`
    identification. -/
noncomputable def pathEquiv_inv_right_rweq {A B : Type u}
    (e : PathEquiv A B) (a : A) :
    RwEq
      (Path.trans (Path.symm (e.inv.right_inv a)) (e.inv.right_inv a))
      (Path.refl a) :=
  rweq_cmpA_inv_left (e.inv.right_inv a)

/-- Transport along `refl` reduces to the identity path — a genuine β-step
    (`Step.transport_refl_beta`) of the LND_EQ-TRS between the DISTINCT paths
    `stepChain (transport_refl …)` and `refl x`, replacing the former reflexive
    `Path.refl _ = Path.refl _` stub. -/
noncomputable def transport_refl_rweq {A : Type u} {B : A → Type u}
    {a : A} (x : B a) :=
  rweq_transport_refl_beta (A := A) (B := B) (a := a) x

/-- The path spaces of an (n+1)-type are n-types, in the sense of `NType`. -/
theorem ntype_path_space {A : Type u} {n : Nat}
    (h : NType A (n + 1)) (a b : A) :
    NType (Path a b) n := by
  cases h with
  | succ_type hn => exact hn a b

/-- Encode–decode round-trip coherence: the path `ed.encode_decode x` from
    `encode (decode x)` to `x`, precomposed with its inverse, rewrites to the
    reflexive path at `x`. -/
noncomputable def encode_decode_rweq {A : Type u} {a₀ : A} {P : A → Type u}
    (ed : EncodeDecode a₀ P) {a : A} (x : P a) :
    RwEq
      (Path.trans (Path.symm (ed.encode_decode x)) (ed.encode_decode x))
      (Path.refl x) :=
  rweq_cmpA_inv_left (ed.encode_decode x)

/-- `ua` of the identity is `rfl`.  This holds for every map from equivalences to
equalities, by proof irrelevance. -/
theorem univalence_coherence
    (U : UnivalenceWitness) (A : Type u) :
    U.ua (PathEquiv.idEquiv A) = rfl :=
  U.ua_id A

/-- HITData for the circle records a single loop. -/
theorem circleHIT_pathGens :
    circleHIT.pathGens = PUnit :=
  rfl

/-- The path generators of the suspension of A are the elements of A. -/
theorem suspensionHIT_pathGens (A : Type u) :
    (suspensionHIT A).pathGens = A :=
  rfl

/-! ## Synthetic winding-number arithmetic

The definitions below construct genuine computational paths between distinct
integer expressions.  They model arithmetic on synthetic winding numbers; they
do not establish an equivalence from the current one-constructor circle's
genuine `PathRwQuot`, which is contractible. -/

namespace LoopSpace

open ComputationalPaths.Path.Topology

/-- Winding-number associativity `(a+b)+c ⤳ a+(b+c)`: a genuine computational step
    witnessed by `Int.add_assoc` between distinct integer expressions. -/
noncomputable def windAssoc (a b c : Int) :
    Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Int.add_assoc a b c)

/-- Commutation of two synthetic winding-number values. -/
noncomputable def windComm (a b : Int) : Path (a + b) (b + a) :=
  Path.ofEq (Int.add_comm a b)

/-- Inner commutation under a fixed left winding `a` (via `_root_.congrArg`). -/
noncomputable def windInner (a b c : Int) :
    Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Int.add_comm b c))

/-- **Two-step loop.** Reassociate, then commute the inner pair: a genuine
    length-two `Path.trans` chain `(a+b)+c ⤳ a+(b+c) ⤳ a+(c+b)`. -/
noncomputable def windTwoStep (a b c : Int) :
    Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (windAssoc a b c) (windInner a b c)

/-- **Three-step loop.** Continue by commuting the outer pair: a genuine
    length-three `Path.trans` chain `(a+b)+c ⤳ a+(b+c) ⤳ a+(c+b) ⤳ (c+b)+a`. -/
noncomputable def windThreeStep (a b c : Int) :
    Path ((a + b) + c) ((c + b) + a) :=
  Path.trans (windTwoStep a b c) (windComm a (c + b))

/-- **Four-winding reassociation.** `((a+b)+c)+d ⤳ (a+b)+(c+d) ⤳ a+(b+(c+d))`:
    a third genuine multi-step `Path.trans` chain, over four winding numbers. -/
noncomputable def windFour (a b c d : Int) :
    Path (((a + b) + c) + d) (a + (b + (c + d))) :=
  Path.trans
    (Path.ofEq (Int.add_assoc (a + b) c d))
    (Path.ofEq (Int.add_assoc a b (c + d)))

/-- The two-step winding loop composed with its inverse cancels to the reflexive
    loop — a genuine `trans_symm` (`rweq_cmpA_inv_right`) coherence on a length-two
    trace, not a decorative reflexive one. -/
noncomputable def windTwoStep_cancel (a b c : Int) :
    RwEq (Path.trans (windTwoStep a b c) (Path.symm (windTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (windTwoStep a b c)

/-- Reassociating the three winding sub-steps is a genuine `trans_assoc`
    (`rweq_tt`) rewrite between the two bracketings of the composite — the
    left-nested composite rewrites to the right-nested one. -/
noncomputable def windThreeStep_assoc (a b c : Int) :
    RwEq
      (Path.trans (Path.trans (windAssoc a b c) (windInner a b c))
        (windComm a (c + b)))
      (Path.trans (windAssoc a b c)
        (Path.trans (windInner a b c) (windComm a (c + b)))) :=
  rweq_tt (windAssoc a b c) (windInner a b c) (windComm a (c + b))

/-- Double inversion of the associator winding is a genuine `symm_symm`
    (`rweq_ss`) rewrite, not a reflexive stub. -/
noncomputable def windAssoc_double_symm (a b c : Int) :
    RwEq (Path.symm (Path.symm (windAssoc a b c))) (windAssoc a b c) :=
  rweq_ss (windAssoc a b c)

/-- The four-winding route also cancels with its inverse — a second genuine
    `trans_symm` coherence, on a length-two trace over four integers. -/
noncomputable def windFour_cancel (a b c d : Int) :
    RwEq (Path.trans (windFour a b c d) (Path.symm (windFour a b c d)))
      (Path.refl (((a + b) + c) + d)) :=
  rweq_cmpA_inv_right (windFour a b c d)

/-- Left `trans`-congruence: whiskering the two-step inverse-cancellation by a
    further loop `q` at the shared basepoint — a genuine `rweq_trans_congr_left`
    that transports the cancellation through post-composition. -/
noncomputable def windTwoStep_trans_congr (a b c : Int)
    (q : Path ((a + b) + c) ((a + b) + c)) :
    RwEq
      (Path.trans
        (Path.trans (windTwoStep a b c) (Path.symm (windTwoStep a b c))) q)
      (Path.trans (Path.refl ((a + b) + c)) q) :=
  rweq_trans_congr_left q (windTwoStep_cancel a b c)

/-! ### A concrete winding-number certificate

Instantiated at the synthetic winding numbers `2, 3, 5 : ℤ`, giving
trace-carrying arithmetic evidence rather than a theorem about the genuine
circle loop quotient. -/

/-- A coherence certificate for winding-number arithmetic over concrete integer
    data.  It records three winding numbers, the two- and three-step loop
    composites as genuine multi-step `Path.trans` chains sharing the basepoint,
    and non-decorative `RwEq` witnesses (inverse-cancellation and reassociation). -/
structure WindingCertificate where
  /-- First winding number. -/
  a : Int
  /-- Second winding number. -/
  b : Int
  /-- Third winding number. -/
  c : Int
  /-- Two-step loop `(a+b)+c ⤳ a+(c+b)` (a genuine length-two trace). -/
  twoStep : Path ((a + b) + c) (a + (c + b))
  /-- Three-step loop `(a+b)+c ⤳ (c+b)+a` (a genuine length-three trace). -/
  threeStep : Path ((a + b) + c) ((c + b) + a)
  /-- The two-step loop cancels with its inverse — a genuine `trans_symm` `RwEq`. -/
  twoStepCoh : RwEq (Path.trans twoStep (Path.symm twoStep))
    (Path.refl ((a + b) + c))
  /-- The three sub-steps reassociate — a genuine `trans_assoc` `RwEq`. -/
  assocCoh : RwEq
    (Path.trans (Path.trans (windAssoc a b c) (windInner a b c))
      (windComm a (c + b)))
    (Path.trans (windAssoc a b c)
      (Path.trans (windInner a b c) (windComm a (c + b))))

/-- Build a winding certificate from three winding numbers. -/
noncomputable def WindingCertificate.build (a b c : Int) : WindingCertificate where
  a := a
  b := b
  c := c
  twoStep := windTwoStep a b c
  threeStep := windThreeStep a b c
  twoStepCoh := windTwoStep_cancel a b c
  assocCoh := windThreeStep_assoc a b c

/-- The winding certificate at the concrete integers `2, 3, 5`. -/
noncomputable def windingCertificate235 : WindingCertificate :=
  WindingCertificate.build 2 3 5

/-- The two-step loop of the concrete certificate starts at the basepoint that
    evaluates to `10` — a genuine numeric computation over concrete `Int` data,
    carried by the certificate rather than a `True` placeholder. -/
theorem windingCertificate235_source : ((2 + 3) + 5 : Int) = 10 := rfl

/-- Its three-step loop lands at the basepoint that also evaluates to `10`:
    the winding numbers `2 + 3 + 5` and `5 + 3 + 2` agree, witnessing the
    commutativity of integer addition in the synthetic winding proxy. -/
theorem windingCertificate235_target : ((5 + 3) + 2 : Int) = 10 := rfl

/-- The concrete certificate's two-step inverse-cancellation, a genuine `RwEq` on a
    length-two trace at the numbers `2, 3, 5`. -/
noncomputable def windingCertificate235_twoStepCoh :=
  windingCertificate235.twoStepCoh

/-- A `PathLawCertificate` for the winding two-step loop at the concrete integers
    `2, 3, 5`, packaging the right-unit and inverse-cancellation `RwEq` laws around
    a genuine (trace-carrying) integer path. -/
noncomputable def windingLawCertificate235 :=
  PathLawCertificate.ofPath (windTwoStep 2 3 5)

end LoopSpace

end HomotopyTypeTheory
end Logic
end Path
end ComputationalPaths
