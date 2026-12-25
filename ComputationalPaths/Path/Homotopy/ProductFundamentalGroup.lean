/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Rewrite.Quot

/-!
# Product Fundamental Group Theorem

This module proves that the fundamental group of a product is the product of
fundamental groups:

  π₁(A × B, (a, b)) ≃ π₁(A, a) × π₁(B, b)

The key technical step is that paths in a product correspond to pairs of paths
in each component, and this correspondence respects rewrite equality `RwEq`.

## Scope

Here `π₁(A, a)` consists of raw paths up to `RwEq`, and `RwEq` relates any two raw paths with the
same endpoints (`rweqAny`).  So this group has one element for every type (`PiOne.eq_id`).
Nontrivial fundamental groups come from presentations: see `PresentedFundamentalGroup.lean`.

## References

- HoTT Book, Theorem 2.6.4 (paths in product types)
- Hatcher, Algebraic Topology, Proposition 1.12
-/

namespace ComputationalPaths
namespace Path

universe u

/-! ## Paths In Product Types -/

section ProductPaths

variable {A : Type u} {B : Type u}

/-- Combine paths in `A` and `B` to a path in `A × B`. -/
@[simp] noncomputable abbrev Path.prod {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') : Path (a, b) (a', b') :=
  Path.prodMk p q

/-- Path product of refl gives a path with trivial `toEq`. -/
@[simp] theorem Path.prod_refl_toEq (a : A) (b : B) :
    (Path.prod (Path.refl a) (Path.refl b)).toEq = rfl := by
  simp

/-- Projecting a product path recovers the first component at the `toEq` level. -/
@[simp] theorem Path.fst_prod {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') :
    (Path.fst (Path.prod p q)).toEq = p.toEq := by
  simp

/-- Projecting a product path recovers the second component at the `toEq` level. -/
@[simp] theorem Path.snd_prod {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') :
    (Path.snd (Path.prod p q)).toEq = q.toEq := by
  simp

/-- Round-trip at the `toEq` level: splitting and recombining a path preserves `toEq`. -/
theorem Path.prod_fst_snd {a a' : A} {b b' : B}
    (p : Path (a, b) (a', b')) :
    (Path.prod (Path.fst p) (Path.snd p)).toEq = p.toEq := by
  simp

/-- Round-trip at the `RwEq` level: recombining projections yields the original path. -/
noncomputable def Path.prod_fst_snd_rweq {a a' : A} {b b' : B}
    (p : Path (a, b) (a', b')) :
    RwEq (Path.prod (Path.fst p) (Path.snd p)) p :=
  by simpa [Path.prod] using (rweq_prod_eta (α := A) (β := B) (p := p))

/-- Product of reflexive paths is rewrite-equivalent to reflexive product path. -/
@[simp] noncomputable def Path.prod_refl_rweq (a : A) (b : B) :
    RwEq (Path.prod (Path.refl a) (Path.refl b)) (Path.refl (a, b)) :=
  rweq_of_eq (by simp [Path.prod])

/-- First projection of a product path recovers the first component up to `RwEq`. -/
@[simp] noncomputable def Path.fst_prod_rweq {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') :
    RwEq (Path.fst (Path.prod p q)) p := by
  simpa [Path.prod] using (rweq_fst_prodMk (α := A) (β := B) (p := p) (q := q))

/-- Second projection of a product path recovers the second component up to `RwEq`. -/
@[simp] noncomputable def Path.snd_prod_rweq {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') :
    RwEq (Path.snd (Path.prod p q)) q := by
  simpa [Path.prod] using (rweq_snd_prodMk (α := A) (β := B) (p := p) (q := q))

/-- The first projection of a product path runs through `p` and then records one
reflexive step at `a'` for each step of `q`. -/
theorem Path.fst_prod_steps {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') :
    (Path.fst (Path.prod p q)).steps =
      p.steps ++ q.steps.map (fun _ => ComputationalPaths.Step.mk a' a' rfl) := by
  simp [Path.congrArg, mapLeft, mapRight, Function.comp_def]

/-- The round trip through the product returns the raw path `p` exactly when `q`
has no steps.  In general it holds only up to `RwEq`, as in `fst_prod_rweq`. -/
theorem Path.fst_prod_eq_iff {a a' : A} {b b' : B}
    (p : Path a a') (q : Path b b') :
    Path.fst (Path.prod p q) = p ↔ q.steps = [] := by
  rw [ext_steps, Path.fst_prod_steps]
  simp

end ProductPaths

/-! ## Product Fundamental Group -/

section ProductFundamentalGroup

variable {A : Type u} {B : Type u}
variable (a : A) (b : B)

/-- Encode a loop in `A × B` as a pair of loops (by projections). -/
noncomputable def prodEncodePath :
    Path (a, b) (a, b) → Path a a × Path b b :=
  fun p => (Path.fst p, Path.snd p)

/-- Decode a pair of loops to a loop in `A × B` (by pairing). -/
noncomputable def prodDecodePath :
    Path a a × Path b b → Path (a, b) (a, b) :=
  fun ⟨p, q⟩ => Path.prod p q

/-- `prodDecodePath` respects `RwEq` componentwise. -/
noncomputable def prodDecodePath_respects_rweq {p₁ p₂ : Path a a} {q₁ q₂ : Path b b}
    (hp : RwEq p₁ p₂) (hq : RwEq q₁ q₂) :
    RwEq (prodDecodePath a b (p₁, q₁)) (prodDecodePath a b (p₂, q₂)) := by
  simpa [prodDecodePath, Path.prod] using
    (rweq_map2_of_rweq (f := Prod.mk) (hp := hp) (hq := hq))

/-- Projections preserve `RwEq` on product paths. -/
noncomputable def prodEncode_respects_rweq {p q : Path (a, b) (a, b)} (h : RwEq p q) :
    RwEq (Path.fst p) (Path.fst q) × RwEq (Path.snd p) (Path.snd q) := by
  exact
    ( by simpa [Path.fst] using (rweq_congrArg_of_rweq (A := A × B) (f := Prod.fst) h),
      by simpa [Path.snd] using (rweq_congrArg_of_rweq (A := A × B) (f := Prod.snd) h) )

/-! ### Quotient-Level Maps -/

/-- Encode at the quotient level: π₁(A × B) → π₁(A) × π₁(B). -/
noncomputable def prodPiOneEncode :
    π₁(A × B, (a, b)) → π₁(A, a) × π₁(B, b) :=
  Quot.lift
    (fun p => (Quot.mk _ (Path.fst p), Quot.mk _ (Path.snd p)))
    (fun _ _ h => by
      have ⟨hfst, hsnd⟩ := prodEncode_respects_rweq (A := A) (B := B) a b (rweq_of_rweqProp h)
      exact Prod.ext (Quot.sound (rweqProp_of_rweq hfst)) (Quot.sound (rweqProp_of_rweq hsnd)))

/-- Decode at the quotient level: π₁(A) × π₁(B) → π₁(A × B). -/
noncomputable def prodPiOneDecode :
    π₁(A, a) × π₁(B, b) → π₁(A × B, (a, b)) :=
  fun ⟨α, β⟩ =>
    Quot.lift (fun p =>
      Quot.lift (fun q => Quot.mk _ (Path.prod p q))
        (fun q₁ q₂ hq =>
          Quot.sound (rweqProp_of_rweq (prodDecodePath_respects_rweq (A := A)
            (B := B) a b (hp := RwEq.refl p) (hq := rweq_of_rweqProp hq))))
        β)
      (fun p₁ p₂ hp => by
        induction β using Quot.ind with
        | _ q =>
            exact Quot.sound (rweqProp_of_rweq (prodDecodePath_respects_rweq (A := A)
              (B := B) a b (hp := rweq_of_rweqProp hp) (hq := RwEq.refl q))))
      α

/-! ### Round-Trips -/

/-- Round-trip: encode ∘ decode = id. -/
theorem prodPiOne_encode_decode (x : π₁(A, a) × π₁(B, b)) :
    prodPiOneEncode a b (prodPiOneDecode a b x) = x := by
  let ⟨α, β⟩ := x
  induction α using Quot.ind with
  | _ p =>
    induction β using Quot.ind with
    | _ q =>
      simp only [prodPiOneDecode, prodPiOneEncode]
      refine Prod.ext ?_ ?_
      · apply Quot.sound
        exact rweqProp_of_rweq
          (Path.fst_prod_rweq (A := A) (B := B) p q)
      · apply Quot.sound
        exact rweqProp_of_rweq
          (Path.snd_prod_rweq (A := A) (B := B) p q)

/-- `Path` witness for the quotient-level round-trip `encode ∘ decode = id`. -/
noncomputable def prodPiOne_encode_decode_path
    (x : π₁(A, a) × π₁(B, b)) :
    Path (prodPiOneEncode a b (prodPiOneDecode a b x)) x :=
  Path.stepChain (prodPiOne_encode_decode (A := A) (B := B) a b x)

/-- Round-trip: decode ∘ encode = id. -/
theorem prodPiOne_decode_encode (γ : π₁(A × B, (a, b))) :
    prodPiOneDecode a b (prodPiOneEncode a b γ) = γ := by
  induction γ using Quot.ind with
  | _ p =>
    simp only [prodPiOneEncode, prodPiOneDecode]
    exact Quot.sound (rweqProp_of_rweq (Path.prod_fst_snd_rweq (A := A) (B := B) (p := p)))

/-- `Path` witness for the quotient-level round-trip `decode ∘ encode = id`. -/
noncomputable def prodPiOne_decode_encode_path
    (γ : π₁(A × B, (a, b))) :
    Path (prodPiOneDecode a b (prodPiOneEncode a b γ)) γ :=
  Path.stepChain (prodPiOne_decode_encode (A := A) (B := B) a b γ)

/-! ## Main Theorem -/

/-- **Product Fundamental Group Theorem**:
    π₁(A × B, (a, b)) ≃ π₁(A, a) × π₁(B, b) -/
noncomputable def prodPiOneEquiv :
    SimpleEquiv (π₁(A × B, (a, b))) (π₁(A, a) × π₁(B, b)) where
  toFun := prodPiOneEncode a b
  invFun := prodPiOneDecode a b
  left_inv := prodPiOne_decode_encode a b
  right_inv := prodPiOne_encode_decode a b

/-- `Path` witness for the backward round-trip of `prodPiOneEquiv`. -/
noncomputable def prodPiOneEquiv_roundtrip_path
    (γ : π₁(A × B, (a, b))) :
    Path (((prodPiOneEquiv a b).invFun ((prodPiOneEquiv a b).toFun γ))) γ :=
  Path.stepChain ((prodPiOneEquiv a b).left_inv γ)

/-- `Path` witness for the forward round-trip of `prodPiOneEquiv`. -/
noncomputable def prodPiOneEquiv_fwdRoundtrip_path
    (x : π₁(A, a) × π₁(B, b)) :
    Path (((prodPiOneEquiv a b).toFun ((prodPiOneEquiv a b).invFun x))) x :=
  Path.stepChain ((prodPiOneEquiv a b).right_inv x)

end ProductFundamentalGroup

/-! ## Application: n-Torus product decomposition -/

section NTorusFundamentalGroup

variable {A : Type u} {B : Type u}

/-- Product decomposition coherence used as the base step for torus-style π₁ products. -/
theorem nTorus_piOne_structure (a : A) (b : B) :
    prodPiOneDecode (A := A) (B := B) a b ∘ prodPiOneEncode (A := A) (B := B) a b = id := by
  funext γ
  exact prodPiOne_decode_encode (A := A) (B := B) a b γ

/-- `Path` witness for the torus-style product decomposition coherence. -/
noncomputable def nTorus_piOne_structure_path (a : A) (b : B) :
    Path
      (prodPiOneDecode (A := A) (B := B) a b ∘ prodPiOneEncode (A := A) (B := B) a b)
      id :=
  Path.stepChain (nTorus_piOne_structure (A := A) (B := B) a b)

/-- Pointwise `Path` form of the torus product decomposition coherence. -/
noncomputable def nTorus_piOne_structure_apply_path
    (a : A) (b : B) (γ : π₁(A × B, (a, b))) :
    Path (prodPiOneDecode (A := A) (B := B) a b (prodPiOneEncode (A := A) (B := B) a b γ)) γ :=
  Path.stepChain (prodPiOne_decode_encode (A := A) (B := B) a b γ)

end NTorusFundamentalGroup

end Path
end ComputationalPaths
