/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutPaths.FullTarget

/-!
# Wedge sums

The case of a wedge, where the target is a free product.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

open Pushout
open Wedge
universe u v
variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

/-! ## Special Case: Wedge Sum (Free Product)

When C is a point, the amalgamated free product of groups is the ordinary free
product, since π₁(pt) is trivial.  As above, `π₁` is the quotient `PathRwQuot`, and the
interfaces of this section ask for a bijection with unreduced words, which is
impossible.
-/

section WedgeSVK

variable {A : Type u} {B : Type u}
variable (a₀ : A) (b₀ : B)

/-! ### Wedge Sum Fundamental Group

Classically, the fundamental group of the wedge sum A ∨ B is the free product
π₁(A) * π₁(B).  The encode-decode method has three parts:

1. **Decode**: Convert a word in π₁(A) and π₁(B) to a loop in A ∨ B
2. **Encode**: Extract the word structure from a loop in A ∨ B
3. **Round-trip**: Show encode ∘ decode and decode ∘ encode are identity

Only the decode map is constructed here.  Decoding is not injective on words
(`wedgeFreeProductDecode_not_injective` in `PushoutSVKInstances.lean`), so part 3
cannot hold for words without the group laws.
-/

/-- The code type for wedge loops at the π₁ level: unreduced words of loop classes,
not the free product of the two groups. -/
abbrev WedgeFreeProductCode : Type u :=
  FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))

/-- Decode: Map a word to a fundamental group element of the wedge.
Each π₁ element is sent to its image in π₁(Wedge). -/
noncomputable def wedgeFreeProductDecode :
    WedgeFreeProductCode a₀ b₀ → π₁(Wedge A B a₀ b₀, Wedge.basepoint)
  | .nil => Quot.mk _ (Path.refl _)
  | .consLeft α rest =>
      -- α : π₁(A, a₀), map α to π₁(Wedge) via inl, then multiply with rest
       let αInWedge : π₁(Wedge A B a₀ b₀, Wedge.basepoint) :=
         Quot.lift
          (fun p => Quot.mk _ (Pushout.inlPath p))
          (fun _ _ hp =>
            Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl (rweq_of_rweqProp hp))))
          α
       piOneMul αInWedge (wedgeFreeProductDecode rest)
  | .consRight β rest =>
      -- β : π₁(B, b₀), wrap with glue path: glue ⋅ inrPath ⋅ glue⁻¹ ⋅ rest
        let βInWedge : π₁(Wedge A B a₀ b₀, Wedge.basepoint) :=
          Quot.lift
           (fun p => Quot.mk _ (Path.trans
               (Wedge.glue (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
               (Path.trans (Pushout.inrPath p)
                 (Path.symm (Wedge.glue (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))))))
          (fun _ _ hp => Quot.sound (rweqProp_of_rweq (
            rweq_trans_congr_right _ (rweq_trans_congr_left _
              (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hp))))))
           β
       piOneMul βInWedge (wedgeFreeProductDecode rest)

/-- Prop-level wedge interface: the *decode* map from unreduced words is bijective.

This would allow constructing an `encode` map by classical choice.  It has no
instances: the empty word and the word with one identity letter decode to the
same class.  See
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible`. -/
-- DEPRECATED: Provably unsatisfiable — nil vs consLeft(0,nil) obstruction.
class HasWedgeSVKDecodeBijective (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Prop where
  bijective :
    Function.Injective (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀) ∧
      Function.Surjective (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀)

/-- Choice-based wedge equivalence from Prop-level bijectivity of decode.
**Vacuous**: `HasWedgeSVKDecodeBijective` has no instances. -/
noncomputable def wedgeFundamentalGroupEquiv_of_decode_bijective
    [HasWedgeSVKDecodeBijective A B a₀ b₀] :
    SimpleEquiv
      (π₁(Wedge A B a₀ b₀, Wedge.basepoint))
      (WedgeFreeProductCode (A := A) (B := B) a₀ b₀) where
  toFun := by
    classical
    intro α
    exact
      Classical.choose
        ((HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).2
          α)
  invFun := wedgeFreeProductDecode (A := A) (B := B) a₀ b₀
  left_inv := by
    classical
    intro α
    simpa using
      Classical.choose_spec
        ((HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).2
          α)
  right_inv := by
    classical
    intro w
    have hinj :
        Function.Injective (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀) :=
      (HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).1
    apply hinj
    simpa using
      Classical.choose_spec
        ((HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).2
          (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀ w))

/-- The decode map respects concatenation of words.
This follows from the associativity of path composition (rweq_tt) and the
identity law (rweq_cmpA_refl_left). -/
theorem wedgeFreeProductDecode_concat (w₁ w₂ : WedgeFreeProductCode a₀ b₀) :
    wedgeFreeProductDecode a₀ b₀ (FreeProductWord.concat w₁ w₂) =
    piOneMul (wedgeFreeProductDecode a₀ b₀ w₁) (wedgeFreeProductDecode a₀ b₀ w₂) := by
  induction w₁ with
  | nil =>
      -- concat nil w₂ = w₂, decode nil = Quot.mk _ (refl _)
      -- Need: decode w₂ = piOneMul (Quot.mk _ refl) (decode w₂)
      simp only [FreeProductWord.concat, wedgeFreeProductDecode]
      exact (piOneMul_refl_left _).symm
  | consLeft α rest ih =>
      -- concat (consLeft α rest) w₂ = consLeft α (concat rest w₂)
      -- decode(consLeft α (concat rest w₂)) = piOneMul αInWedge (decode(concat rest w₂))
      -- By ih: decode(concat rest w₂) = piOneMul (decode rest) (decode w₂)
      -- So decode(consLeft α (concat rest w₂)) = piOneMul αInWedge (piOneMul
      -- (decode rest) (decode w₂))
      -- By associativity: = piOneMul (piOneMul αInWedge (decode rest)) (decode w₂)
      --                  = piOneMul (decode(consLeft α rest)) (decode w₂)
      simp only [FreeProductWord.concat, wedgeFreeProductDecode]
      rw [ih]
      exact (piOneMul_assoc _ _ _).symm
  | consRight β rest ih =>
      -- Same pattern: use ih and associativity
      simp only [FreeProductWord.concat, wedgeFreeProductDecode]
      rw [ih]
      exact (piOneMul_assoc _ _ _).symm

/-! Encode function for wedge loops.

The encode function extracts word structure from a loop. The key insight is that
any loop at the basepoint is RwEq-equivalent to one built from:
- Paths within inl(A) → left letters
- Glue-inrPath-glue⁻¹ sequences → right letters

Since we work with π₁ (quotient by RwEq), encode only needs to be well-defined
on equivalence classes, which follows from RwEq implying equal underlying equality.

**Implementation**: We define encode directly using the property that RwEq-equivalent
paths have equal underlying equality (p.toEq = q.toEq), so any reasonable encoding
function is well-defined on the quotient.

 The actual word extraction would normally use a code family. In this codebase we
 expose the missing encode direction for wedge sums via the explicit typeclass
`WedgeSVKInstances.HasWedgeSVKEncodeData` (see the `WedgeEncodeAPI` re-export near
the end of this file). -/

/-- `wedgeFreeProductDecode` is `pushoutDecode` specialised to `PUnit'`. -/
theorem wedgeFreeProductDecode_eq_pushoutDecode (a₀ : A) (b₀ : B) :
    wedgeFreeProductDecode (A := A) (B := B) a₀ b₀ =
      pushoutDecode (A := A) (B := B) (C := PUnit')
        (f := fun _ : PUnit' => a₀)
        (g := fun _ : PUnit' => b₀)
        PUnit'.unit := by
  funext w
  induction w with
  | nil => rfl
  | consLeft α rest ih =>
      simp [wedgeFreeProductDecode, pushoutDecode_consLeft, pushoutPiOneInl, ih,
        Wedge.inl, Wedge.basepoint, Wedge.wedgeBasepoint]
  | consRight β rest ih =>
      simp [wedgeFreeProductDecode, pushoutDecode_consRight, pushoutPiOneInr, ih,
        Wedge.inl, Wedge.inr, Wedge.glue, Wedge.basepoint, Wedge.wedgeBasepoint]

/-! Decode after encode gives back the original loop (at π₁ level).

This is the key round-trip property: encoding a loop extracts its word structure,
and decoding that word reconstructs a loop in the same equivalence class.

In the code family approach, this follows from:
1. Transport along refl is identity
2. Transport along inlPath α corresponds to prepending a left letter
3. Transport along glue sequences corresponds to prepending a right letter
4. decode reverses these operations exactly -/
-- (The round-trip property is re-stated later as `wedgeDecodeEncodeAxiom`,
-- now under the minimal wedge-specific assumptions.)

/-! Classically, the fundamental group of a wedge sum is the free product.

This is the simplest case of SVK, where the gluing space is a point.  It is
proved for presented loops in `PresentedSeifertVanKampen.lean`; the interface
`HasWedgeSVKDecodeBijective` above cannot be satisfied. -/

end WedgeSVK

/-! ## SVK Interfaces for Wedge Sums

The typeclasses of the general case, restated for wedge sums (C = PUnit'), and the
instances that derive one from another.  `HasWedgeSVKEncodeDecode` and
`HasWedgeSVKEncodeData` have no instances at all, so everything that assumes them is
vacuous.
-/

namespace WedgeSVKInstances

variable {A : Type u} {B : Type u} (a₀ : A) (b₀ : B)

/-- An encode map for wedge sums, as an explicit assumption.  This is any function from
loop classes to words; the round-trip conditions are the classes below. -/
class HasWedgeSVKEncodeQuot (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Type u where
  /-- Encode at the quotient level: π₁(Wedge) → FreeProductWord. -/
  encodeQuot :
      π₁(Wedge A B a₀ b₀, Wedge.basepoint) →
      FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))

/-- Encode at the quotient level (from `HasWedgeSVKEncodeQuot`). -/
noncomputable def wedgeEncodeQuotPrim [HasWedgeSVKEncodeQuot A B a₀ b₀] :
    π₁(Wedge A B a₀ b₀, Wedge.basepoint) →
    FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) :=
  HasWedgeSVKEncodeQuot.encodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

/-- Round-trip law: `decode ∘ encode = id` (at π₁ level). -/
class HasWedgeSVKDecodeEncode (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [HasWedgeSVKEncodeQuot A B a₀ b₀] : Prop where
  decode_encode :
    ∀ p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint,
      pushoutDecode (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit
          (wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p)) = Quot.mk _ p

/-- Round-trip law: `encode ∘ decode = id` on words (wedge case).

**DEPRECATED**: This class is provably unsatisfiable for all types.
The strict word-level round-trip `encodeQuot (pushoutDecode w) = w` requires
`pushoutDecode` to be injective on raw `FreeProductWord`s, but `nil` and
`consLeft 0 nil` both decode to the identity in π₁ while being structurally
distinct words. Therefore no `encodeQuot` can return `nil` for one and
`consLeft 0 nil` for the other.

Use the general-pushout `HasPushoutSVKEncodeDecodeFull` interface instead,
which uses `FullAmalgEquiv`.

See
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible`
for the formal obstruction after specializing the pushout to `PUnit'`. -/
-- DEPRECATED: Provably unsatisfiable — nil vs consLeft(0,nil) obstruction.
class HasWedgeSVKEncodeDecode (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [HasWedgeSVKEncodeQuot A B a₀ b₀] : Prop where
  encode_decode :
    ∀ w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)),
      wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀
          (pushoutDecode (A := A) (B := B) (C := PUnit')
            (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w) = w

/-- Full encode/decode data for wedge sums (both round-trip laws).

**Vacuous**: the field `encode_decode` is false for all types, by
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKEncodeData_impossible`. -/
-- DEPRECATED: Contains impossible field (encode_decode); see HasWedgeSVKEncodeDecode.
class HasWedgeSVKEncodeData (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Type u extends
    HasWedgeSVKEncodeQuot A B a₀ b₀ where
  /-- `decode ∘ encode = id` on loop representatives (hence on π₁). -/
  decode_encode :
      ∀ p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint,
        pushoutDecode (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit
          (encodeQuot (Quot.mk _ p)) = Quot.mk _ p

  /-- `encode ∘ decode = id` as an equality on words (wedge case). -/
  encode_decode :
      ∀ w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)),
        encodeQuot
          (pushoutDecode (A := A) (B := B) (C := PUnit')
            (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w) = w

noncomputable instance (priority := 100) hasWedgeSVKDecodeEncode_of_encodeData
    (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) [HasWedgeSVKEncodeData A B a₀ b₀] :
    HasWedgeSVKDecodeEncode A B a₀ b₀ where
  decode_encode :=
    HasWedgeSVKEncodeData.decode_encode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

noncomputable instance (priority := 100) hasWedgeSVKEncodeDecode_of_encodeData
    (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) [HasWedgeSVKEncodeData A B a₀ b₀] :
    HasWedgeSVKEncodeDecode A B a₀ b₀ where
  encode_decode :=
    HasWedgeSVKEncodeData.encode_decode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

/-- `decode ∘ encode = id` on loop representatives (from `HasWedgeSVKEncodeData`). -/
theorem wedgeDecodeEncodePrim
    [HasWedgeSVKEncodeQuot A B a₀ b₀] [HasWedgeSVKDecodeEncode A B a₀ b₀]
    (p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint) :
    pushoutDecode (A := A) (B := B) (C := PUnit')
      (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit
      (wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p)) = Quot.mk _ p :=
  HasWedgeSVKDecodeEncode.decode_encode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) p

/-- `encode ∘ decode = id` on words (from `HasWedgeSVKEncodeData`). -/
theorem wedgeEncodeDecodeQuotPrim
    [HasWedgeSVKEncodeQuot A B a₀ b₀] [HasWedgeSVKEncodeDecode A B a₀ b₀]
    (w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))) :
    wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀
      (pushoutDecode (A := A) (B := B) (C := PUnit')
        (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w) = w :=
  HasWedgeSVKEncodeDecode.encode_decode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w

/-- Wedge decode is bijective, derived from the explicit wedge encode/decode assumptions. -/
noncomputable instance (priority := 200) instHasWedgeSVKDecodeBijective_of_encode
    [HasWedgeSVKEncodeQuot A B a₀ b₀]
    [HasWedgeSVKDecodeEncode A B a₀ b₀]
    [HasWedgeSVKEncodeDecode A B a₀ b₀] :
    HasWedgeSVKDecodeBijective A B a₀ b₀ where
  bijective := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ h
      have h' :=
        _root_.congrArg (wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀) h
      have hw₁ :
          wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (wedgeFreeProductDecode a₀ b₀ w₁) = w₁ := by
        simpa [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
          using wedgeEncodeDecodeQuotPrim (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w₁
      have hw₂ :
          wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (wedgeFreeProductDecode a₀ b₀ w₂) = w₂ := by
        simpa [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
          using wedgeEncodeDecodeQuotPrim (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w₂
      simpa [hw₁, hw₂] using h'
    · intro α
      induction α using Quot.ind with
      | _ p =>
        refine ⟨wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p), ?_⟩
        rw [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
        exact wedgeDecodeEncodePrim (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) p

/-- AmalgEquiv version of wedgeEncodeDecodeQuotPrim for HasPushoutSVKEncodeData. -/
theorem wedgeEncodeDecodeQuotPrim_amalg
    [HasWedgeSVKEncodeQuot A B a₀ b₀] [HasWedgeSVKEncodeDecode A B a₀ b₀]
    (w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))) :
    AmalgEquiv
      (piOneFmap (A := A) (C := PUnit') (f := fun _ => a₀) PUnit'.unit)
      (piOneGmap (B := B) (C := PUnit') (g := fun _ => b₀) PUnit'.unit)
      (wedgeEncodeQuotPrim a₀ b₀
        (pushoutDecode (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w))
      w := by
  rw [wedgeEncodeDecodeQuotPrim]
  exact AmalgEquiv.refl w

/-- `HasPushoutSVKEncodeData` for wedge sums, from `HasWedgeSVKEncodeData`.  Neither
class has an instance without hypotheses, since both are false for all types. -/
noncomputable instance hasPushoutSVKEncodeData [HasWedgeSVKEncodeData A B a₀ b₀] :
    HasPushoutSVKEncodeData A B PUnit'
      (fun _ => a₀) (fun _ => b₀) PUnit'.unit where
  encodeQuot := wedgeEncodeQuotPrim a₀ b₀
  decode_encode := fun p => by
    simp only [wedgeEncodeQuotPrim]
    exact wedgeDecodeEncodePrim a₀ b₀ p
  encode_decode := fun w => wedgeEncodeDecodeQuotPrim_amalg a₀ b₀ w

/- The wedge equivalence is obtained directly from
`wedgeFundamentalGroupEquiv_of_decode_bijective` or the wedge encode/decode
assumptions; no wrapper instance is needed. -/
end WedgeSVKInstances

/-! ## Wedge Encode API (minimal assumptions)

The legacy wedge-encode helpers in the `WedgeSVK` section used the generic
`HasPushoutSVKEncodeData` specialization to `PUnit'`. Now that wedge encoding is
packaged explicitly as `WedgeSVKInstances.HasWedgeSVKEncodeData`, we provide a
small API that depends only on this wedge-specific class.  That class is false for all
types, so these declarations never apply.
-/

section WedgeEncodeAPI

variable {A : Type u} {B : Type u} (a₀ : A) (b₀ : B)

/-- Encode on loop representatives, using the wedge-specific encode data. -/
noncomputable def wedgeEncodeAxiom (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀] :
    LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint →
      FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) :=
  fun p =>
    WedgeSVKInstances.wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p)

/-- Encode respects RwEq (as it factors through π₁). -/
theorem wedgeEncodeAxiom_respects_rweq (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀]
    {p q : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint}
    (h : RwEq p q) :
    wedgeEncodeAxiom A B a₀ b₀ p = wedgeEncodeAxiom A B a₀ b₀ q := by
  unfold wedgeEncodeAxiom
  exact
    _root_.congrArg (WedgeSVKInstances.wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀)
      (Quot.sound h)

/-- Encode at the quotient level: π₁(Wedge) → FreeProductWord. -/
noncomputable def wedgeEncodeQuot
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀] :
    π₁(Wedge A B a₀ b₀, Wedge.basepoint) → WedgeFreeProductCode a₀ b₀ :=
  WedgeSVKInstances.wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀

/-- Computation rule for `wedgeEncodeQuot` on representatives. -/
@[simp] theorem wedgeEncodeQuot_mk
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀]
    (p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint) :
    wedgeEncodeQuot (A := A) (B := B) a₀ b₀ (Quot.mk _ p) =
      wedgeEncodeAxiom A B a₀ b₀ p :=
  rfl

/-- Decode after encode gives back the original loop (at π₁ level). -/
theorem wedgeDecodeEncodeAxiom (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀]
    (p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint) :
    wedgeFreeProductDecode a₀ b₀ (wedgeEncodeAxiom A B a₀ b₀ p) = Quot.mk _ p := by
  -- Reduce to the corresponding statement phrased with `pushoutDecode`.
  rw [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
  exact
    WedgeSVKInstances.wedgeDecodeEncodePrim (A := A) (B := B) a₀ b₀ p

end WedgeEncodeAPI

/-! ## Summary

**Words and their quotients.**

1. `FreeProductWord`: unreduced words with letters in two types, with `concat`,
   `inverse` and `length`.  `isReduced` says that the sides alternate.
2. `AmalgamatedWords`: words up to `i₁ h = i₂ h` alone.  It is a monoid, and
   `one_ne_inl` and `mul_inv_eq_one_iff` show that it is not a group.
3. `FullAmalgamatedFreeProduct`: words up to `i₁ h = i₂ h` and the group laws of the
   factors.  This is the amalgamated free product of groups: the group laws are
   `mul_assoc'`, `one_mul'`, `mul_one'`, `mul_inv_cancel` and `inv_mul_cancel`, and the
   universal property is `lift`, `lift_mul`, `lift_inl`, `lift_inr` and `lift_unique`.
4. `GeneratorWord`, with `OneGeneratorWord` and `TwoGeneratorWord`: unreduced words in
   generators and their inverses.  The free group is the quotient `FreeGroupOn`, and
   `OneGeneratorWord.freeGroupOnUnitEquivInt` identifies the one on one generator with `ℤ`.

**Decoding.**  `wedgeDecode`, `wedgeFreeProductDecode` and `pushoutDecode` turn a word
into a loop, and `piOneInl` and `piOneInr` are the maps induced by the injections.
`pushoutDecodeAmalg` and `pushoutDecodeFullAmalg` descend to the two quotients.

**Equivalences for `PathRwQuot`.**  None of these computes a nontrivial group.

- Vacuous, because their hypotheses are false for all types: `seifertVanKampenEquiv`
  (`HasPushoutSVKEncodeDecode`), `seifertVanKampenEquiv_of_decodeAmalg_bijective`
  (`HasPushoutSVKDecodeAmalgBijective`) and
  `wedgeFundamentalGroupEquiv_of_decode_bijective` (`HasWedgeSVKDecodeBijective`).
  Everything that assumes `HasPushoutSVKEncodeData` or `HasWedgeSVKEncodeData` is
  vacuous too.  `PushoutSVKInstances.AmalgamationOnlyObstruction` has the proofs.
- Between types with one element: `seifertVanKampenFullEquiv` and
  `seifertVanKampenFullEquiv_of_decodeFullAmalg_bijective`.
  `PushoutSVKInstances.CollapsedFullTarget` has the proof.
- True by the definition of its relation: `WedgeProvenance.wedgeProvenanceEquiv`.

The Seifert-van Kampen theorem with nontrivial groups is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`, whose target is
`FullAmalgamatedFreeProduct`.
-/

end CompPath
end Path
end ComputationalPaths
