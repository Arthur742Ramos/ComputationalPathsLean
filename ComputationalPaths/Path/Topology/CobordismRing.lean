/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Complex Cobordism and Formal Group Laws

This module formalizes complex cobordism MU, the Lazard ring, Quillen's
theorem, the Brown-Peterson spectrum, and the Landweber exact functor
theorem using computational paths.

## Mathematical Background

Complex cobordism MU is the Thom spectrum associated to the universal
complex vector bundle. Its coefficient ring MU_* is isomorphic to the
Lazard ring L, which classifies one-dimensional commutative formal group
laws. Key results:

- **Formal group law**: F(x,y) = x + y + Σ a_{ij} x^i y^j
- **Lazard ring**: the universal ring L classifying formal group laws
- **Quillen's theorem**: MU_* ≅ L ≅ ℤ[x₁, x₂, …] with |x_i| = 2i
- **Brown-Peterson spectrum**: BP with BP_* = ℤ_{(p)}[v₁, v₂, …]
- **Adams-Novikov spectral sequence**: E₂ = Ext_{BP_*BP}(BP_*, BP_*) ⇒ π_*(S)_{(p)}
- **Landweber exact functor theorem**: criteria for MU_*-modules to give
  cohomology theories

## Main results

- `LazardRing.equiv`: the universal property determines the Lazard ring
- `LazardRing.law_ne_additive`: its law is not the additive one
- `nSeries_multiplicative`: `1 + [n](x) = (1 + x)ⁿ` for the multiplicative law
- `p_series_multiplicative`: modulo `p` its `p`-series is `xᵖ`, so its height is 1
- `multiplicative_exact`, `additive_not_exact`: Landweber's criterion holds for the
  multiplicative law over the integers and fails for the additive law
- `not_formalGroup`: `x + y + x y²` is not a formal group law

- `BrownPetersonSpectrum.vGen_injective`, `BrownPetersonSpectrum.not_int`: the coefficients
  `ℤ_(p)[v₁, v₂, …]` of BP have distinct generators and are not the integers

The formal group laws are those of Mathlib.  Complex cobordism itself is only recorded
as data: `ComplexCobordismMU` is a commutative ring with a commutative formal group law next to
pointed types with structure maps, and `QuillenTheorem` assumes the isomorphism with the Lazard
ring.  Neither is derived from a Thom spectrum here.  The link between the second page of the
Adams-Novikov spectral sequence and Ext is not recorded either.

## References

- Quillen, "On the formal group laws of unoriented and complex cobordism theory"
- Adams, "Stable Homotopy and Generalised Homology"
- Ravenel, "Complex Cobordism and Stable Homotopy Groups of Spheres"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace CobordismRing

universe u v

/-! ## Formal Group Laws -/

/-- The additive law is not the multiplicative law, over a nontrivial ring. -/
theorem additive_ne_multiplicative (R : Type u) [CommRing R] [Nontrivial R] :
    (FormalGroup.𝔾ₐ : FormalGroup R) ≠ FormalGroup.𝔾ₘ := by
  intro h
  have h1 := _root_.congrArg FormalGroup.toPowerSeries h
  rw [FormalGroup.𝔾ₐ_toPowerSeries, FormalGroup.𝔾ₘ_toPowerSeries] at h1
  have h2 : (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
    have h3 := _root_.congrArg
      (fun f => f - (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) h1
    simpa using h3.symm
  have h4 := _root_.congrArg
    (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)) h2
  simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial] at h4

/-- Change of rings, twice. -/
theorem map_map {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (F : FormalGroup R)
    (f : R →+* S) (g : S →+* T) : (F.map f).map g = F.map (g.comp f) := by
  ext1
  ext n
  simp

/-- Change of rings along the identity. -/
theorem map_id {R : Type*} [CommRing R] (F : FormalGroup R) :
    F.map (RingHom.id R) = F := by
  ext1
  ext n
  simp

/-- The additive law is defined over the integers. -/
theorem map_additive {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (FormalGroup.𝔾ₐ : FormalGroup R).map f = FormalGroup.𝔾ₐ := by
  ext1
  simp

/-- The series `x + y + x y²` satisfies the unit laws, but it is not associative:
at `(1, 1, 1)` the two sides are 7 and 13. -/
theorem not_formalGroup :
    ¬ ∃ F : FormalGroup ℤ, F.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 := by
  rintro ⟨F, hF⟩
  have h0 := F.zero_constantCoeff
  have aux₁ := MvPowerSeries.HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 h0
  have aux₂ := MvPowerSeries.HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 h0
  have ha := F.assoc
  have hs : ∀ a : Fin 2 → MvPowerSeries (Fin 3) ℤ, MvPowerSeries.HasSubst a →
      F.toPowerSeries.subst a = a 0 + a 1 + a 0 * a 1 ^ 2 := by
    intro a hh
    rw [hF, MvPowerSeries.subst_add hh, MvPowerSeries.subst_add hh,
      MvPowerSeries.subst_mul hh, MvPowerSeries.subst_pow hh, MvPowerSeries.subst_X hh,
      MvPowerSeries.subst_X hh]
  rw [hs _ aux₁, hs _ aux₂] at ha
  simp only [hs _ MvPowerSeries.HasSubst.X_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at ha
  let x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hp : x + y + x * y ^ 2 + z + (x + y + x * y ^ 2) * z ^ 2 =
      x + (y + z + y * z ^ 2) + x * (y + z + y * z ^ 2) ^ 2 := by
    apply MvPolynomial.coe_injective (σ := Fin 3) (R := ℤ)
    simpa [x, y, z] using ha
  have he := _root_.congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) hp
  simp [x, y, z] at he

/-! ## The n-series -/

/-- The `n`-series: the sum of `n` copies of `x` for the group law. -/
noncomputable def nSeries {R : Type u} [CommRing R] (F : FormalGroup R) :
    Nat → PowerSeries R
  | 0 => 0
  | n + 1 => MvPowerSeries.subst ![nSeries F n, PowerSeries.X] F.toPowerSeries

/-- The `n`-series has no constant term. -/
theorem nSeries_constantCoeff {R : Type u} [CommRing R] (F : FormalGroup R) (n : Nat) :
    MvPowerSeries.constantCoeff (nSeries F n) = 0 := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
      have hh : MvPowerSeries.HasSubst ![nSeries F n, (PowerSeries.X : PowerSeries R)] :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by
          fin_cases s
          · exact ih
          · simp [PowerSeries.X])
      exact MvPowerSeries.constantCoeff_subst_eq_zero hh (fun s => by
          fin_cases s
          · exact ih
          · simp [PowerSeries.X]) F.zero_constantCoeff

/-- So the series can be substituted. -/
theorem nSeries_hasSubst {R : Type u} [CommRing R] (F : FormalGroup R) (n : Nat) :
    MvPowerSeries.HasSubst ![nSeries F n, (PowerSeries.X : PowerSeries R)] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by
    fin_cases s
    · exact nSeries_constantCoeff F n
    · simp [PowerSeries.X])

/-- The `1`-series is `x`. -/
theorem nSeries_one {R : Type u} [CommRing R] (F : FormalGroup R) :
    nSeries F 1 = PowerSeries.X :=
  F.zero_add PowerSeries.HasSubst.X'

/-- For the additive law, `[n](x) = n x`. -/
theorem nSeries_additive {R : Type u} [CommRing R] (n : Nat) :
    nSeries (FormalGroup.𝔾ₐ : FormalGroup R) n = (n : PowerSeries R) * PowerSeries.X := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
      have hh := nSeries_hasSubst (FormalGroup.𝔾ₐ : FormalGroup R) n
      rw [nSeries, FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hh,
        MvPowerSeries.subst_X hh, MvPowerSeries.subst_X hh]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ih]
      push_cast
      ring

/-- For the multiplicative law, `1 + [n](x) = (1 + x)ⁿ`. -/
theorem nSeries_multiplicative {R : Type u} [CommRing R] (n : Nat) :
    1 + nSeries (FormalGroup.𝔾ₘ : FormalGroup R) n = (1 + PowerSeries.X) ^ n := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
      have hh := nSeries_hasSubst (FormalGroup.𝔾ₘ : FormalGroup R) n
      rw [nSeries, FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hh,
        MvPowerSeries.subst_add hh, MvPowerSeries.subst_mul hh,
        MvPowerSeries.subst_X hh, MvPowerSeries.subst_X hh]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [pow_succ, ← ih]
      ring

/-- Modulo `p` the `p`-series of the multiplicative law is `xᵖ`: its height is 1. -/
theorem p_series_multiplicative (p : Nat) [Fact p.Prime] :
    nSeries (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)) p = PowerSeries.X ^ p := by
  have h := nSeries_multiplicative (R := ZMod p) p
  have : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  rw [add_pow_char, one_pow] at h
  exact add_left_cancel h

/-- Modulo `p` the `p`-series of the additive law is 0: its height is infinite. -/
theorem p_series_additive (p : Nat) [Fact p.Prime] :
    nSeries (FormalGroup.𝔾ₐ : FormalGroup (ZMod p)) p = 0 := by
  have : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  rw [nSeries_additive, CharP.cast_eq_zero, zero_mul]

/-! ## Lazard Ring -/

/-- The Lazard ring: the universal ring classifying commutative formal group laws. -/
structure LazardRing where
  /-- Carrier. -/
  carrier : Type u
  /-- The ring structure. -/
  ring : CommRing carrier
  /-- The universal formal group law over L. -/
  universalFGL : FormalGroup carrier
  /-- It is commutative. -/
  comm : universalFGL.IsComm
  /-- Universality: each law over `R` comes from a unique ring map `L → R`. -/
  universal : ∀ (R : Type u) [CommRing R] (F : FormalGroup R) [F.IsComm],
    ∃! f : carrier →+* R, universalFGL.map f = F

instance (L : LazardRing.{u}) : CommRing L.carrier := L.ring

/-- The map that classifies a formal group law. -/
noncomputable def LazardRing.classify (L : LazardRing.{u}) {R : Type u} [CommRing R]
    (F : FormalGroup R) [F.IsComm] : L.carrier →+* R :=
  (L.universal R F).choose

/-- It carries the universal law to the given one. -/
noncomputable def LazardRing.classify_path (L : LazardRing.{u}) {R : Type u} [CommRing R]
    (F : FormalGroup R) [F.IsComm] : Path (L.universalFGL.map (L.classify F)) F :=
  Path.stepChain (L.universal R F).choose_spec.1

/-- Maps out of the Lazard ring are determined by the image of the universal law. -/
theorem LazardRing.hom_ext (L : LazardRing.{u}) {R : Type u} [CommRing R]
    (F : FormalGroup R) [F.IsComm] {f g : L.carrier →+* R}
    (hf : L.universalFGL.map f = F) (hg : L.universalFGL.map g = F) : f = g :=
  (L.universal R F).unique hf hg

/-- Two Lazard rings are isomorphic, by a map that preserves the universal laws. -/
noncomputable def LazardRing.equiv (L M : LazardRing.{u}) : L.carrier ≃+* M.carrier :=
  haveI := L.comm
  haveI := M.comm
  RingEquiv.ofRingHom (L.classify M.universalFGL) (M.classify L.universalFGL)
    (M.hom_ext M.universalFGL
      (by rw [← map_map, (M.classify_path L.universalFGL).toEq,
            (L.classify_path M.universalFGL).toEq])
      (map_id _))
    (L.hom_ext L.universalFGL
      (by rw [← map_map, (L.classify_path M.universalFGL).toEq,
            (M.classify_path L.universalFGL).toEq])
      (map_id _))

/-- The universal law is not additive, because the multiplicative law over the integers
is one of its images. -/
theorem LazardRing.law_ne_additive (L : LazardRing.{0}) :
    L.universalFGL ≠ FormalGroup.𝔾ₐ := by
  intro h
  have h1 := (L.classify_path (FormalGroup.𝔾ₘ : FormalGroup ℤ)).toEq
  rw [h, map_additive] at h1
  exact additive_ne_multiplicative ℤ h1

/-! ## Complex Cobordism Spectrum MU -/

/-- Data in the shape of the complex cobordism spectrum MU: pointed types with structure maps,
and a commutative ring with a commutative formal group law.

Nothing here ties the ring or the law to the levels, or forces the ring to be `MU_*`.  For
instance the integers with the additive law and one-point levels are such data
(`additiveExample`).  What singles out the ring of complex cobordism is that its law is
universal, which is what `QuillenTheorem` adds. -/
structure ComplexCobordismMU where
  /-- The spectrum levels. -/
  level : Nat → Type u
  /-- Basepoints. -/
  base : (n : Nat) → level n
  /-- Structure maps Σ(level n) → level (n+1). -/
  structureMap : (n : Nat) → level n → level (n + 1)
  /-- They preserve the basepoints. -/
  structureMap_base : ∀ n, Path (structureMap n (base n)) (base (n + 1))
  /-- The coefficient ring MU_*. -/
  coeffRing : Type u
  /-- Its ring structure. -/
  ring : CommRing coeffRing
  /-- The formal group law of the first Chern class of a tensor product. -/
  law : FormalGroup coeffRing
  /-- It is commutative. -/
  comm : law.IsComm

instance (M : ComplexCobordismMU.{u}) : CommRing M.coeffRing := M.ring

/-- The integers with the additive law and one-point levels.  This is not complex cobordism. -/
noncomputable def ComplexCobordismMU.additiveExample : ComplexCobordismMU.{0} where
  level := fun _ => PUnit
  base := fun _ => PUnit.unit
  structureMap := fun _ x => x
  structureMap_base := fun _ => Path.refl _
  coeffRing := ℤ
  ring := inferInstance
  law := FormalGroup.𝔾ₐ
  comm := inferInstance

/-- The conclusion of Quillen's theorem, as data: the map `L → MU_*` that classifies the formal
group law is an isomorphism.

The isomorphism is assumed.  Quillen's theorem, that the ring of complex cobordism has this
property, is not proved here. -/
structure QuillenTheorem where
  /-- The MU spectrum. -/
  mu : ComplexCobordismMU.{u}
  /-- The Lazard ring. -/
  lazard : LazardRing.{u}
  /-- The isomorphism. -/
  iso : lazard.carrier ≃+* mu.coeffRing
  /-- It carries the universal law to the law of MU. -/
  law_eq : Path (lazard.universalFGL.map iso.toRingHom) mu.law

/-- The additive law over the integers does not satisfy it: `QuillenTheorem` is a condition on the
ring and its law. -/
theorem quillen_not_additive (Q : QuillenTheorem.{0}) :
    Q.mu ≠ ComplexCobordismMU.additiveExample := by
  rintro h
  have hl : ∀ M : ComplexCobordismMU.{0}, M = ComplexCobordismMU.additiveExample →
      M.law = FormalGroup.𝔾ₐ := by
    rintro _ rfl
    rfl
  have h1 := Q.law_eq.toEq.trans (hl _ h)
  apply Q.lazard.law_ne_additive
  have h2 := _root_.congrArg (fun F => F.map Q.iso.symm.toRingHom) h1
  simp only [map_map, map_additive] at h2
  have h3 : Q.iso.symm.toRingHom.comp Q.iso.toRingHom = RingHom.id _ := by
    ext x
    simp
  rwa [h3, map_id] at h2

/-- So the formal group law of MU is universal too. -/
theorem quillen_universal (Q : QuillenTheorem.{u}) (R : Type u) [CommRing R]
    (F : FormalGroup R) [F.IsComm] :
    ∃! f : Q.mu.coeffRing →+* R, Q.mu.law.map f = F := by
  refine ⟨(Q.lazard.classify F).comp Q.iso.symm.toRingHom, ?_, ?_⟩
  · show Q.mu.law.map _ = F
    rw [← Q.law_eq.toEq, map_map]
    have h : ((Q.lazard.classify F).comp Q.iso.symm.toRingHom).comp Q.iso.toRingHom =
        Q.lazard.classify F := by
      ext x
      simp
    rw [h]
    exact (Q.lazard.classify_path F).toEq
  · intro g hg
    have h : g.comp Q.iso.toRingHom = Q.lazard.classify F :=
      Q.lazard.hom_ext F (by rw [← map_map, Q.law_eq.toEq]; exact hg)
        (Q.lazard.classify_path F).toEq
    rw [← h]
    ext x
    simp

/-! ## Brown-Peterson Spectrum -/

/-- The ring `ℤ_(p)` of fractions whose denominator is prime to `p`, inside `ℚ`. -/
def pLocalIntegers (p : Nat) (hp : p.Prime) : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  one_mem' := fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  add_mem' := fun {a b} ha hb h =>
    ((hp.dvd_mul).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  mul_mem' := fun {a b} ha hb h =>
    ((hp.dvd_mul).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  neg_mem' := fun {a} ha h => ha (by simpa using h)

/-- The coefficient ring of the Brown-Peterson spectrum BP at a prime p, with types for the
levels of the spectrum.

The ring is the polynomial ring `ℤ_(p)[v₁, v₂, …]`.  The levels are arbitrary types: that the ring
is the ring of homotopy groups of a spectrum with these levels is not part of the data. -/
structure BrownPetersonSpectrum where
  /-- The prime. -/
  prime : Nat
  /-- Primality. -/
  isPrime : prime.Prime
  /-- Spectrum levels. -/
  level : Nat → Type u
  /-- Coefficient ring BP_* = ℤ_{(p)}[v₁, v₂, …]. -/
  coeffRing : Type u
  /-- Its ring structure. -/
  ring : CommRing coeffRing
  /-- The generators v_n, for instance those of Hazewinkel. -/
  vGen : Nat → coeffRing
  /-- By convention `v₀ = p`. -/
  vGen_zero : Path (vGen 0) (prime : coeffRing)
  /-- The ring is a polynomial ring over `ℤ_(p)`. -/
  polynomial : MvPolynomial Nat (pLocalIntegers prime isPrime) ≃+* coeffRing
  /-- Its variables are `v₁, v₂, …`. -/
  polynomial_vGen : ∀ n, Path (polynomial (MvPolynomial.X n)) (vGen (n + 1))

instance (B : BrownPetersonSpectrum.{u}) : CommRing B.coeffRing := B.ring

namespace BrownPetersonSpectrum

/-- The ring `ℤ_(p)[v₁, v₂, …]` itself, with one-point levels. -/
noncomputable def ofPrime (p : Nat) (hp : p.Prime) : BrownPetersonSpectrum.{0} where
  prime := p
  isPrime := hp
  level := fun _ => PUnit
  coeffRing := MvPolynomial Nat (pLocalIntegers p hp)
  ring := inferInstance
  vGen := fun n => n.casesOn (p : MvPolynomial Nat (pLocalIntegers p hp)) MvPolynomial.X
  vGen_zero := Path.refl _
  polynomial := RingEquiv.refl _
  polynomial_vGen := fun _ => Path.refl _

/-- The generators `v₁, v₂, …` are distinct. -/
theorem vGen_injective (B : BrownPetersonSpectrum.{u}) :
    Function.Injective (fun n => B.vGen (n + 1)) := by
  intro m n h
  have h1 : B.polynomial (MvPolynomial.X m) = B.polynomial (MvPolynomial.X n) :=
    (B.polynomial_vGen m).toEq.trans (h.trans (B.polynomial_vGen n).toEq.symm)
  exact MvPolynomial.X_injective (B.polynomial.injective h1)

/-- Numbers prime to `p` are invertible in the coefficient ring. -/
theorem isUnit_natCast (B : BrownPetersonSpectrum.{u}) (m : Nat) (hm : ¬ B.prime ∣ m) :
    IsUnit (m : B.coeffRing) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero _)
  have hd : ((m : ℚ)⁻¹).den = m := by
    rw [Rat.inv_natCast_den, if_neg hm0]
  let y : pLocalIntegers B.prime B.isPrime := ⟨(m : ℚ)⁻¹, by
    show ¬ B.prime ∣ ((m : ℚ)⁻¹).den
    rwa [hd]⟩
  have hy : ((m : pLocalIntegers B.prime B.isPrime)) * y = 1 := by
    apply Subtype.ext
    show ((m : pLocalIntegers B.prime B.isPrime) : ℚ) * (m : ℚ)⁻¹ = 1
    rw [Subring.coe_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast hm0)
  have h := (IsUnit.of_mul_eq_one _ hy).map
    (B.polynomial.toRingHom.comp (MvPolynomial.C (σ := Nat)))
  simpa using h

/-- The coefficient ring is not the ring of integers. -/
theorem not_int (B : BrownPetersonSpectrum.{0}) : IsEmpty (B.coeffRing ≃+* ℤ) := by
  refine ⟨fun e => ?_⟩
  have hp := B.isPrime.two_le
  have h1 : ¬ B.prime ∣ B.prime + 1 := fun h =>
    B.isPrime.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl _)).1 h))
  have h2 := (B.isUnit_natCast _ h1).map e.toRingHom
  have h3 : IsUnit ((B.prime + 1 : Nat) : ℤ) := by simpa using h2
  have h4 := Int.isUnit_iff.1 h3
  omega

end BrownPetersonSpectrum

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- The ring of BP is a retract of the ring of MU localized at p, by ring maps.  That the first
ring is a localization of `MU_*` is not part of the data; it follows that numbers prime to `p` are
invertible in it (`BPSummand.isUnit_natCast`). -/
structure BPSummand where
  /-- The MU spectrum, localized. -/
  mu : ComplexCobordismMU.{u}
  /-- The BP spectrum. -/
  bp : BrownPetersonSpectrum.{v}
  /-- Projection MU_{(p)} → BP. -/
  proj : mu.coeffRing →+* bp.coeffRing
  /-- Inclusion BP → MU_{(p)}. -/
  incl : bp.coeffRing →+* mu.coeffRing
  /-- Retract condition. -/
  retract : ∀ x, Path (proj (incl x)) x

/-- The inclusion of the summand is injective. -/
theorem BPSummand.incl_injective (B : BPSummand.{u, v}) : Function.Injective B.incl := by
  intro x y h
  rw [← (B.retract x).toEq, ← (B.retract y).toEq, h]

/-- Numbers prime to `p` are invertible in the localized ring of MU. -/
theorem BPSummand.isUnit_natCast (B : BPSummand.{u, v}) (m : Nat) (hm : ¬ B.bp.prime ∣ m) :
    IsUnit (m : B.mu.coeffRing) := by
  simpa using (B.bp.isUnit_natCast m hm).map B.incl

/-- So the integers are not such a ring: a localization is needed. -/
theorem BPSummand.mu_ne_additiveExample (B : BPSummand.{0, v}) :
    B.mu ≠ ComplexCobordismMU.additiveExample := by
  intro h
  have key : ∀ M : ComplexCobordismMU.{0}, M = ComplexCobordismMU.additiveExample →
      ∀ m : Nat, IsUnit (m : M.coeffRing) → m = 1 := by
    rintro _ rfl m hm
    have := Int.isUnit_iff.1 (show IsUnit (m : ℤ) from hm)
    omega
  have hp := B.bp.isPrime.two_le
  have h1 : ¬ B.bp.prime ∣ B.bp.prime + 1 := fun h =>
    B.bp.isPrime.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl _)).1 h))
  have h2 := key _ h _ (B.isUnit_natCast _ h1)
  omega

/-! ## Adams-Novikov Spectral Sequence -/

/-- Data in the shape of the second page of the Adams-Novikov spectral sequence based on BP: a
bigraded abelian group with an additive differential `d₂` of square zero.

In the spectral sequence the groups are `Ext^{s,t}_{BP_*BP}(BP_*, BP_*)`.  This is not recorded:
the operations `BP_*BP` and Ext over them are not defined here. -/
structure AdamsNovikovSS where
  /-- The BP spectrum. -/
  bp : BrownPetersonSpectrum.{u}
  /-- The group in Ext degree `s` and internal degree `t`. -/
  e2Page : Nat → Nat → Type u
  /-- It is an abelian group. -/
  group : ∀ s t, AddCommGroup (e2Page s t)
  /-- The differential `d₂`.  It raises `s` by 2 and `t` by 1, so it lowers the stem
  `t - s` by 1. -/
  d2 : (s t : Nat) → e2Page s t →+ e2Page (s + 2) (t + 1)
  /-- Its square is zero. -/
  d2_sq : ∀ s t x, Path (d2 (s + 2) (t + 1) (d2 s t x)) 0

namespace AdamsNovikovSS

instance (E : AdamsNovikovSS.{u}) (s t : Nat) : AddCommGroup (E.e2Page s t) := E.group s t

/-- Zero classes. -/
def zero (E : AdamsNovikovSS.{u}) (s t : Nat) : E.e2Page s t := 0

/-- The boundaries in the target of `d₂` are cycles. -/
theorem range_le_ker (E : AdamsNovikovSS.{u}) (s t : Nat) :
    (E.d2 s t).range ≤ (E.d2 (s + 2) (t + 1)).ker := by
  rintro _ ⟨x, rfl⟩
  exact (E.d2_sq s t x).toEq

/-- The third page at `(s + 2, t + 1)`: cycles modulo boundaries. -/
abbrev e3Page (E : AdamsNovikovSS.{u}) (s t : Nat) : Type u :=
  (E.d2 (s + 2) (t + 1)).ker ⧸ (E.d2 s t).range.addSubgroupOf (E.d2 (s + 2) (t + 1)).ker

/-- A page with a differential that is not zero: `d₂ (a, b) = (0, a)` on `ℤ × ℤ`. -/
noncomputable def shiftExample (p : Nat) (hp : p.Prime) : AdamsNovikovSS.{0} where
  bp := BrownPetersonSpectrum.ofPrime p hp
  e2Page := fun _ _ => ℤ × ℤ
  group := fun _ _ => inferInstance
  d2 := fun _ _ => (AddMonoidHom.inr ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)
  d2_sq := fun _ _ _ => Path.stepChain (by simp)

theorem shiftExample_d2 (p : Nat) (hp : p.Prime) (s t : Nat) :
    (shiftExample p hp).d2 s t ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)
  exact one_ne_zero (_root_.congrArg Prod.snd (show ((0, 1) : ℤ × ℤ) = (0, 0) from h1))

end AdamsNovikovSS

/-! ## Landweber Exact Functor Theorem -/

/-- The element `vₙ` of a formal group law at the prime `p`: the coefficient of `x^(pⁿ)`
in the `p`-series. -/
noncomputable def vElement {R : Type u} [CommRing R] (F : FormalGroup R) (p n : Nat) : R :=
  PowerSeries.coeff (p ^ n) (nSeries F p)

/-- The ideal generated by `v₀, …, vₙ₋₁`. -/
noncomputable def vIdeal {R : Type u} [CommRing R] (F : FormalGroup R) (p n : Nat) :
    Ideal R :=
  Ideal.span {x | ∃ i, i < n ∧ x = vElement F p i}

/-- Landweber's criterion at the prime `p`: the elements `v₀, v₁, …` form a regular
sequence. -/
def LandweberExact {R : Type u} [CommRing R] (F : FormalGroup R) (p : Nat) : Prop :=
  ∀ (n : Nat) (x : R), vElement F p n * x ∈ vIdeal F p n → x ∈ vIdeal F p n

/-- The elements `vₙ` of the multiplicative law are binomial coefficients. -/
theorem vElement_multiplicative (R : Type u) [CommRing R] (p n : Nat) (hp : 0 < p) :
    vElement (FormalGroup.𝔾ₘ : FormalGroup R) p n = (p.choose (p ^ n) : R) := by
  have h := _root_.congrArg (PowerSeries.coeff (p ^ n))
    (nSeries_multiplicative (R := R) p)
  have h0 : p ^ n ≠ 0 := pow_ne_zero _ (by omega)
  rw [map_add, PowerSeries.coeff_one, if_neg h0, zero_add] at h
  rw [vElement, h]
  have h1 : ((1 + PowerSeries.X : PowerSeries R)) ^ p =
      (((1 + Polynomial.X : Polynomial R) ^ p : Polynomial R) : PowerSeries R) := by
    simp
  rw [h1, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- For the additive law only `v₀` is not zero. -/
theorem vElement_additive (R : Type u) [CommRing R] (p n : Nat) :
    vElement (FormalGroup.𝔾ₐ : FormalGroup R) p n = if p ^ n = 1 then (p : R) else 0 := by
  rw [vElement, nSeries_additive]
  have h : (p : PowerSeries R) = PowerSeries.C (p : R) := by simp
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split <;> simp

/-- Landweber's criterion holds for the multiplicative law over the integers, at every
prime.  This gives complex K-theory. -/
theorem multiplicative_exact (p : Nat) (hp : p.Prime) :
    LandweberExact (FormalGroup.𝔾ₘ : FormalGroup ℤ) p := by
  have h0 : vElement (FormalGroup.𝔾ₘ : FormalGroup ℤ) p 0 = p := by
    rw [vElement_multiplicative _ _ _ hp.pos]
    simp
  have h1 : vElement (FormalGroup.𝔾ₘ : FormalGroup ℤ) p 1 = 1 := by
    rw [vElement_multiplicative _ _ _ hp.pos]
    simp
  intro n x hx
  rcases n with _ | _ | n
  · have hz : vIdeal (FormalGroup.𝔾ₘ : FormalGroup ℤ) p 0 = ⊥ := by
      rw [vIdeal, Ideal.span_eq_bot]
      rintro y ⟨i, hi, -⟩
      omega
    rw [hz, Ideal.mem_bot, h0] at hx
    rw [hz, Ideal.mem_bot]
    rcases mul_eq_zero.1 hx with h | h
    · exact absurd (by exact_mod_cast h) hp.ne_zero
    · exact h
  · rwa [h1, one_mul] at hx
  · have ht : (1 : ℤ) ∈ vIdeal (FormalGroup.𝔾ₘ : FormalGroup ℤ) p (n + 2) :=
      Ideal.subset_span ⟨1, by omega, h1.symm⟩
    rw [(Ideal.eq_top_iff_one _).2 ht]
    trivial

/-- It fails for the additive law over the integers: integral homology is not obtained
from complex cobordism by a change of rings. -/
theorem additive_not_exact (p : Nat) (hp : p.Prime) :
    ¬ LandweberExact (FormalGroup.𝔾ₐ : FormalGroup ℤ) p := by
  intro h
  have h1 : vElement (FormalGroup.𝔾ₐ : FormalGroup ℤ) p 1 = 0 := by
    rw [vElement_additive, if_neg]
    rw [pow_one]
    exact hp.one_lt.ne'
  have h2 := h 1 1 (by rw [h1, zero_mul]; exact Ideal.zero_mem _)
  have hs : vIdeal (FormalGroup.𝔾ₐ : FormalGroup ℤ) p 1 ≤ Ideal.span {(p : ℤ)} := by
    rw [vIdeal, Ideal.span_le]
    rintro y ⟨i, hi, rfl⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [vElement_additive]
    simp
  have h3 := Ideal.mem_span_singleton.1 (hs h2)
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

end CobordismRing
end Topology
end Path
end ComputationalPaths
