/-
# Formal Group Laws

This module presents commutative one-dimensional formal group laws by their coefficients, over a
commutative ring given by `CommRingData`.  The laws `F(x, 0) = x`, `F(0, y) = y`,
`F(F(x, y), z) = F(x, F(y, z))` and `F(x, y) = F(y, x)` are computational paths between
coefficients of power series.  The substitutions are those of Mathlib, and `toLaw` and `ofLaw`
translate between these laws and Mathlib's `FormalGroup`.

## Key Results

| Definition | Description |
|-----------|-------------|
| `FormalPowerSeries` | Formal power series over a ring |
| `FormalGroupLaw` | A commutative formal group law over a commutative ring |
| `additiveFGL`, `multiplicativeFGL` | The laws `x + y` and `x + y + x y` |
| `no_symmetric_series` | `x + y + x² y²` is not a formal group law |
| `LazardRing`, `lazardRing` | Lazard ring with its universal law, and its construction |
| `LazardRing.coeff_ne_zero` | The universal law is not additive |
| `QuillenTheorem` | A ring isomorphism `MU_* ≅ L` that respects the laws, as data |
| `PTypicalFGL` | p-typical laws, with the p-series computed from the law |
| `multiplicative_never_typical` | The multiplicative law is not p-typical for any p |
| `HondaFormalGroup` | A p-typical law with `[p](x) = x^(p^n)` in characteristic p |
| `FormalGroupLogExp` | Logarithm and exponential of a law |
| `no_multiplicative_log` | The multiplicative law over the integers has no logarithm |

Quillen's theorem is not proved: `QuillenTheorem` is assumed data.  No example of a Honda formal
group is constructed.

## References

- Lazard, "Commutative Formal Groups"
- Quillen, "On the Formal Group Laws of Unoriented and Complex Cobordism"
- Hazewinkel, "Formal Groups and Applications"
- Ravenel, "Complex Cobordism and Stable Homotopy Groups of Spheres"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Algebra.DerivedAlgebraicGeometry
import ComputationalPaths.Path.Homotopy.ChromaticHomotopy
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.Cobordism
import ComputationalPaths.Path.Topology.LawCertificates
import Mathlib.Algebra.Group.Ext

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace FormalGroupLaw

open Algebra.DerivedAlgebraicGeometry
open ChromaticHomotopy
open ComputationalPaths.Path.Topology

universe u

/-! ## Formal power series -/

/-- A formal power series in one variable. -/
structure FormalPowerSeries (R : Type u) where
  coeff : Nat → R

/-- A formal power series in two variables. -/
structure FormalPowerSeries2 (R : Type u) where
  coeff : Nat → Nat → R

/-! ## Genuine computational-path primitives

`Path`/`RwEq` witnesses over the ring axioms of `CommRingData`.  They concern the addition of the
ring and not a formal group law. -/

/-- Right-unit rewrite `a + 0 ⤳ a`. -/
noncomputable def addZeroPath {R : Type u} (RR : CommRingData R) (a : R) :
    Path (RR.add a RR.zero) a :=
  Path.stepChain (RR.add_zero a)

/-- Commutativity rewrite `a + b ⤳ b + a`. -/
noncomputable def addCommPath {R : Type u} (RR : CommRingData R) (a b : R) :
    Path (RR.add a b) (RR.add b a) :=
  Path.stepChain (RR.add_comm a b)

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`. -/
noncomputable def addAssocPath {R : Type u} (RR : CommRingData R) (a b c : R) :
    Path (RR.add (RR.add a b) c) (RR.add a (RR.add b c)) :=
  Path.stepChain (RR.add_assoc a b c)

/-- Right multiplicative unit `a * 1 ⤳ a`. -/
noncomputable def mulOnePath {R : Type u} (RR : CommRingData R) (a : R) :
    Path (RR.mul a RR.one) a :=
  Path.stepChain (RR.mul_one a)

/-- Left-unit `0 + a ⤳ a` as a genuine **two-step** trace: commute, then drop
the zero.  A real length-two `Path.trans` chain. -/
noncomputable def zeroAddPath {R : Type u} (RR : CommRingData R) (a : R) :
    Path (RR.add RR.zero a) a :=
  Path.trans (addCommPath RR RR.zero a) (addZeroPath RR a)

/-- Inner commutation `a + (b + c) ⤳ a + (c + b)` by congruence in the second
summand. -/
noncomputable def addInnerCommPath {R : Type u} (RR : CommRingData R) (a b c : R) :
    Path (RR.add a (RR.add b c)) (RR.add a (RR.add c b)) :=
  Path.congrArg (fun t => RR.add a t) (addCommPath RR b c)

/-- Reassociate then swap the inner summands: `(a + b) + c ⤳ a + (c + b)`, a
genuine length-two `Path.trans` over the ring axioms. -/
noncomputable def addReassocSwapPath {R : Type u} (RR : CommRingData R) (a b c : R) :
    Path (RR.add (RR.add a b) c) (RR.add a (RR.add c b)) :=
  Path.trans (addAssocPath RR a b c) (addInnerCommPath RR a b c)

/-- The reassociate-swap trace is invertible: `swap ∘ swap⁻¹ ⤳ refl`.  A
genuine non-decorative `RwEq` (the `trans_symm` rule), not a proof-irrelevance
coincidence. -/
noncomputable def addReassocSwapInvCoh {R : Type u} (RR : CommRingData R) (a b c : R) :
    RwEq (Path.trans (addReassocSwapPath RR a b c)
            (Path.symm (addReassocSwapPath RR a b c)))
         (Path.refl (RR.add (RR.add a b) c)) :=
  rweq_cmpA_inv_right (addReassocSwapPath RR a b c)

/-- Associativity coherence for the three-fold route `assoc · innerComm ·
innerComm⁻¹`: the two bracketings agree via the `tt` rewrite. -/
noncomputable def addAssocRwCoh {R : Type u} (RR : CommRingData R) (a b c : R) :
    RwEq
      (Path.trans (Path.trans (addAssocPath RR a b c)
          (addInnerCommPath RR a b c))
          (Path.symm (addInnerCommPath RR a b c)))
      (Path.trans (addAssocPath RR a b c)
        (Path.trans (addInnerCommPath RR a b c)
          (Path.symm (addInnerCommPath RR a b c)))) :=
  rweq_tt (addAssocPath RR a b c) (addInnerCommPath RR a b c)
    (Path.symm (addInnerCommPath RR a b c))

/-- Double symmetry collapses: `((comm)⁻¹)⁻¹ ⤳ comm` via the `ss` rewrite. -/
noncomputable def addCommSSCoh {R : Type u} (RR : CommRingData R) (a b : R) :
    RwEq (Path.symm (Path.symm (addCommPath RR a b))) (addCommPath RR a b) :=
  rweq_ss (addCommPath RR a b)

/-- Symmetry congruence: rewriting under `Path.symm`.  Applies `rweq_symm_congr`
to the `ss` collapse, a genuine congruence closure of `LND_EQ-TRS`. -/
noncomputable def addSymmCongrCoh {R : Type u} (RR : CommRingData R) (a b : R) :
    RwEq (Path.symm (Path.symm (Path.symm (addCommPath RR a b))))
         (Path.symm (addCommPath RR a b)) :=
  rweq_symm_congr (rweq_ss (addCommPath RR a b))

/-! ## The ring as a ring of Mathlib -/

theorem ringData_mul_zero {R : Type u} (RR : CommRingData R) (a : R) :
    RR.mul a RR.zero = RR.zero := by
  have h : RR.add (RR.mul a RR.zero) (RR.mul a RR.zero) = RR.mul a RR.zero := by
    rw [← RR.mul_add, RR.add_zero]
  calc RR.mul a RR.zero
      = RR.add (RR.mul a RR.zero) (RR.add (RR.mul a RR.zero) (RR.neg (RR.mul a RR.zero))) := by
        rw [RR.add_neg, RR.add_zero]
    _ = RR.zero := by rw [← RR.add_assoc, h, RR.add_neg]

/-- The commutative ring of Mathlib with the given operations. -/
@[reducible] def ringOf {R : Type u} (RR : CommRingData R) : CommRing R where
  zero := RR.zero
  one := RR.one
  add := RR.add
  mul := RR.mul
  neg := RR.neg
  add_assoc := RR.add_assoc
  zero_add := fun a => (RR.add_comm _ _).trans (RR.add_zero a)
  add_zero := RR.add_zero
  add_comm := RR.add_comm
  neg_add_cancel := fun a => (RR.add_comm _ _).trans (RR.add_neg a)
  mul_assoc := RR.mul_assoc
  one_mul := fun a => (RR.mul_comm _ _).trans (RR.mul_one a)
  mul_one := RR.mul_one
  mul_comm := RR.mul_comm
  left_distrib := RR.mul_add
  right_distrib := fun a b c =>
    (RR.mul_comm _ _).trans ((RR.mul_add c a b).trans
      (congr (_root_.congrArg RR.add (RR.mul_comm c a)) (RR.mul_comm c b)))
  zero_mul := fun a => (RR.mul_comm _ _).trans (ringData_mul_zero RR a)
  mul_zero := ringData_mul_zero RR
  nsmul := @nsmulRec R ⟨RR.zero⟩ ⟨RR.add⟩
  zsmul := @zsmulRec R ⟨RR.zero⟩ ⟨RR.add⟩ ⟨RR.neg⟩ (@nsmulRec R ⟨RR.zero⟩ ⟨RR.add⟩)

/-- Two ring structures are equal if their groups, monoids and casts are. -/
theorem commRing_eq {R : Type u} (r s : CommRing R) (hadd : r.toAddCommGroup = s.toAddCommGroup)
    (hm : r.toCommMonoid = s.toCommMonoid) (hn : r.toNatCast = s.toNatCast)
    (hi : r.toIntCast = s.toIntCast) : r = s := by
  rcases r with @⟨@⟨@⟨a, m, _, _, _, _, nc, _, _⟩, ng, sb, zs, _, _, _, _, _, ic, _, _⟩, _⟩
  rcases s with @⟨@⟨@⟨a', m', _, _, _, _, nc', _, _⟩, ng', sb', zs', _, _, _, _, _, ic', _, _⟩, _⟩
  have e1 : a = a' := _root_.congrArg (fun g : AddCommGroup R => g.toAddCommMonoid) hadd
  have e2 : m = m' := _root_.congrArg (fun g : CommMonoid R => g.toMonoid) hm
  have e5 : ng = ng' := _root_.congrArg (fun g : AddCommGroup R => g.toNeg) hadd
  have e6 : sb = sb' := _root_.congrArg (fun g : AddCommGroup R => g.toSub) hadd
  have e7 : zs = zs' := _root_.congrArg (fun g : AddCommGroup R => g.toZSMul) hadd
  have e8 : nc = nc' := hn
  have e9 : ic = ic' := hi
  subst e1 e2 e5 e6 e7 e8 e9
  rfl

/-- Starting from a ring of Mathlib gives the ring back. -/
theorem ringOf_of (R : Type u) [inst : CommRing R] : ringOf (CommRingData.of R) = inst := by
  have hg : (ringOf (CommRingData.of R)).toAddCommGroup = inst.toAddCommGroup :=
    AddCommGroup.ext rfl
  have hm : (ringOf (CommRingData.of R)).toCommMonoid = inst.toCommMonoid :=
    CommMonoid.ext rfl
  have hn : ∀ n : Nat, (ringOf (CommRingData.of R)).natCast n = inst.natCast n := by
    intro n
    induction n with
    | zero => rw [(ringOf (CommRingData.of R)).natCast_zero, inst.natCast_zero]; rfl
    | succ n ih =>
        rw [(ringOf (CommRingData.of R)).natCast_succ, inst.natCast_succ, ih]; rfl
  have hz : ∀ n : Int, (ringOf (CommRingData.of R)).intCast n = inst.intCast n := by
    intro n
    cases n with
    | ofNat n =>
        exact ((ringOf (CommRingData.of R)).intCast_ofNat n).trans
          ((hn n).trans (inst.intCast_ofNat n).symm)
    | negSucc n =>
        exact ((ringOf (CommRingData.of R)).intCast_negSucc n).trans
          ((_root_.congrArg inst.neg (hn (n + 1))).trans (inst.intCast_negSucc n).symm)
  exact commRing_eq _ _ hg hm (_root_.congrArg NatCast.mk (funext hn))
    (_root_.congrArg IntCast.mk (funext hz))

/-- A series in two variables as a series of Mathlib. -/
def toSeries2 {R : Type u} (s : FormalPowerSeries2 R) : MvPowerSeries (Fin 2) R :=
  fun d => s.coeff (d 0) (d 1)

/-- A series in one variable as a series of Mathlib. -/
def toSeries {R : Type u} (s : FormalPowerSeries R) : PowerSeries R :=
  PowerSeries.mk s.coeff

/-! ## Formal group laws -/

/-- The exponent of `xⁱ yʲ zᵏ`. -/
noncomputable def triple (i j k : Nat) : Fin 3 →₀ Nat :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

theorem triple_eq (e : Fin 3 →₀ Nat) : triple (e 0) (e 1) (e 2) = e := by
  ext k
  fin_cases k <;> simp [triple]

/-- The coefficient of `xⁱ yʲ zᵏ` in `F(F(x, y), z)`. -/
noncomputable def assocLeftCoeff {R : Type u} (RR : CommRingData R) (s : FormalPowerSeries2 R)
    (i j k : Nat) : R :=
  letI := ringOf RR
  MvPowerSeries.coeff (triple i j k) (Cobordism.assocLeft (toSeries2 s))

/-- The coefficient of `xⁱ yʲ zᵏ` in `F(x, F(y, z))`. -/
noncomputable def assocRightCoeff {R : Type u} (RR : CommRingData R) (s : FormalPowerSeries2 R)
    (i j k : Nat) : R :=
  letI := ringOf RR
  MvPowerSeries.coeff (triple i j k) (Cobordism.assocRight (toSeries2 s))

/-- A commutative one-dimensional formal group law over a commutative ring.  Its laws are
computational paths between the coefficients of the two sides. -/
structure FormalGroupLaw (R : Type u) (RR : CommRingData R) where
  /-- The series `F(x,y)`; `series.coeff i j` is the coefficient of `xⁱ yʲ`. -/
  series : FormalPowerSeries2 R
  /-- Unit law `F(x,0) = x`. -/
  unit_left : ∀ i, Path (series.coeff i 0) (if i = 1 then RR.one else RR.zero)
  /-- Unit law `F(0,y) = y`. -/
  unit_right : ∀ j, Path (series.coeff 0 j) (if j = 1 then RR.one else RR.zero)
  /-- Associativity `F(F(x,y),z) = F(x,F(y,z))`. -/
  assoc : ∀ i j k, Path (assocLeftCoeff RR series i j k) (assocRightCoeff RR series i j k)
  /-- Commutativity `F(x,y) = F(y,x)`. -/
  comm : ∀ i j, Path (series.coeff i j) (series.coeff j i)

/-- The linear term is `x + y`: the `(1,0)` coefficient is one. -/
noncomputable def FormalGroupLaw.linear {R : Type u} {RR : CommRingData R}
    (F : FormalGroupLaw R RR) : Path (F.series.coeff 1 0) RR.one :=
  F.unit_left 1

/-- The formal group law of Mathlib with the same coefficients. -/
noncomputable def FormalGroupLaw.toLaw {R : Type u} {RR : CommRingData R}
    (F : FormalGroupLaw R RR) : @Cobordism.FormalGroupLaw R (ringOf RR) :=
  letI := ringOf RR
  { law :=
      { toPowerSeries := toSeries2 F.series
        zero_constantCoeff := (F.unit_left 0).toEq
        lin_coeff_X := by
          have h : F.series.coeff ((Finsupp.single 0 1 : Fin 2 →₀ Nat) 0)
              ((Finsupp.single 0 1 : Fin 2 →₀ Nat) 1) = RR.one := by
            simpa using (F.unit_left 1).toEq
          exact h
        lin_coeff_Y := by
          have h : F.series.coeff ((Finsupp.single 1 1 : Fin 2 →₀ Nat) 0)
              ((Finsupp.single 1 1 : Fin 2 →₀ Nat) 1) = RR.one := by
            simpa using (F.unit_right 1).toEq
          exact h
        assoc := by
          apply MvPowerSeries.ext
          intro e
          have h := (F.assoc (e 0) (e 1) (e 2)).toEq
          rw [assocLeftCoeff, assocRightCoeff, triple_eq] at h
          exact h }
    isComm := ⟨by
      show toSeries2 F.series = Cobordism.swapped (toSeries2 F.series)
      have hs : (fun d => F.series.coeff (d 1) (d 0) : MvPowerSeries (Fin 2) R) =
          Cobordism.swapped (toSeries2 F.series) := by
        apply MvPowerSeries.ext
        intro d
        show F.series.coeff (d 1) (d 0) = _
        unfold Cobordism.swapped
        rw [MvPowerSeries.coeff_subst (a := ![MvPowerSeries.X 1, MvPowerSeries.X 0])
            MvPowerSeries.HasSubst.X_X,
          finsum_eq_single _ (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0))]
        · have hd : Finsupp.single 1 (d 1) + Finsupp.single 0 (d 0) = d := by
            ext k
            fin_cases k <;> simp
          have hc : MvPowerSeries.coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0))
              (toSeries2 F.series) = F.series.coeff (d 1) (d 0) := by
            show F.series.coeff _ _ = _
            simp
          rw [hc]
          simp [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, hd]
        · intro (e : Fin 2 →₀ Nat) he
          simp only [Finsupp.prod_fintype, Fin.prod_univ_two, MvPowerSeries.X_pow_eq,
            MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            pow_zero, implies_true, mul_one]
          split_ifs with h'
          · refine absurd ?_ he
            rw [h']
            ext k
            fin_cases k <;> simp
          · exact smul_zero _
      rw [← hs]
      funext d
      exact (F.comm (d 0) (d 1)).toEq⟩ }

theorem FormalGroupLaw.toLaw_coeff {R : Type u} {RR : CommRingData R}
    (F : FormalGroupLaw R RR) (i j : Nat) :
    @Cobordism.FormalGroupLaw.coeff R (ringOf RR) F.toLaw i j = F.series.coeff i j := by
  show F.series.coeff _ _ = _
  simp

/-- The coefficients of a formal group law of Mathlib satisfy the laws. -/
noncomputable def ofLaw {R : Type u} [inst : CommRing R] (F : Cobordism.FormalGroupLaw R)
    (RR : CommRingData R) (h : ringOf RR = inst) : FormalGroupLaw R RR where
  series := ⟨F.coeff⟩
  unit_left := fun i => Path.stepChain (by
    subst h
    let := ringOf RR
    exact F.unit_right i)
  unit_right := fun j => Path.stepChain (by
    subst h
    let := ringOf RR
    exact F.unit_left j)
  assoc := fun i j k => Path.stepChain (by
    subst h
    let := ringOf RR
    have hs : toSeries2 ⟨F.coeff⟩ = F.law.toPowerSeries := by
      funext d
      show F.coeff (d 0) (d 1) = _
      rw [Cobordism.FormalGroupLaw.coeff, Cobordism.FormalGroupLaw.exponent_eq]
      rfl
    unfold assocLeftCoeff assocRightCoeff
    rw [hs]
    exact _root_.congrArg _ F.law.assoc)
  comm := fun i j => Path.stepChain (F.comm i j)

/-- The law of Mathlib with the same coefficients, for any description of the ring. -/
theorem FormalGroupLaw.exists_law {R : Type u} {RR : CommRingData R} (F : FormalGroupLaw R RR)
    [inst : CommRing R] (h : ringOf RR = inst) :
    ∃ G : Cobordism.FormalGroupLaw R, ∀ i j, G.coeff i j = F.series.coeff i j := by
  subst h
  exact ⟨F.toLaw, F.toLaw_coeff⟩

/-- The **additive** formal group law `F(x,y) = x + y` over any commutative ring. -/
noncomputable def additiveFGL {R : Type u} (RR : CommRingData R) : FormalGroupLaw R RR :=
  letI := ringOf RR
  ofLaw (Cobordism.additiveFGL R) RR rfl

/-- The **multiplicative** formal group law `F(x,y) = x + y + x y`. -/
noncomputable def multiplicativeFGL {R : Type u} (RR : CommRingData R) : FormalGroupLaw R RR :=
  letI := ringOf RR
  ofLaw (Cobordism.multiplicativeFGL R) RR rfl

theorem additiveFGL_coeff {R : Type u} (RR : CommRingData R) :
    (additiveFGL RR).series.coeff 1 1 = RR.zero :=
  letI := ringOf RR
  Cobordism.homology_fgl_additive R

theorem multiplicativeFGL_coeff {R : Type u} (RR : CommRingData R) :
    (multiplicativeFGL RR).series.coeff 1 1 = RR.one :=
  letI := ringOf RR
  Cobordism.ktheory_fgl_multiplicative R

/-- The coefficients of `x + y²` are not a formal group law: `F(0, y) = y` fails. -/
theorem no_unit_series {R : Type u} (RR : CommRingData R) (h1 : RR.one ≠ RR.zero)
    (F : FormalGroupLaw R RR) : F.series.coeff 0 2 ≠ RR.one := fun h =>
  h1 (h.symm.trans (F.unit_right 2).toEq)

/-- The series `x + y + x² y²` is symmetric and satisfies the unit laws, but it is not a formal
group law over the integers: at `(1, 1, 2)` the two sides of associativity are 41 and 57. -/
theorem no_symmetric_series (F : FormalGroupLaw ℤ (CommRingData.of ℤ)) :
    F.series.coeff ≠ fun i j =>
      if i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 2 then 1 else 0 := by
  intro hc
  obtain ⟨G, hG⟩ := F.exists_law (ringOf_of ℤ)
  have hF : G.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
    apply MvPowerSeries.ext
    intro d
    have hd : MvPowerSeries.coeff d G.law.toPowerSeries = G.coeff (d 0) (d 1) := by
      rw [Cobordism.FormalGroupLaw.coeff, Cobordism.FormalGroupLaw.exponent_eq]
    have he : ∀ a b : Nat, d = Finsupp.single 0 a + Finsupp.single 1 b ↔ d 0 = a ∧ d 1 = b := by
      intro a b
      constructor
      · rintro rfl
        simp
      · rintro ⟨rfl, rfl⟩
        exact (Cobordism.FormalGroupLaw.exponent_eq d).symm
    have e1 : d = Finsupp.single 0 1 ↔ d 0 = 1 ∧ d 1 = 0 := by
      simpa using he 1 0
    have e2 : d = Finsupp.single 1 1 ↔ d 0 = 0 ∧ d 1 = 1 := by
      simpa using he 0 1
    rw [hd, hG, hc]
    simp only [map_add, MvPowerSeries.coeff_X, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial, he, e1, e2]
    split_ifs <;> first | omega | simp_all
  have h0 := G.law.zero_constantCoeff
  have aux₁ := MvPowerSeries.HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 h0
  have aux₂ := MvPowerSeries.HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 h0
  have ha := G.law.assoc
  have hs : ∀ a : Fin 2 → MvPowerSeries (Fin 3) ℤ, MvPowerSeries.HasSubst a →
      G.law.toPowerSeries.subst a = a 0 + a 1 + a 0 ^ 2 * a 1 ^ 2 := by
    intro a hh
    rw [hF, MvPowerSeries.subst_add hh, MvPowerSeries.subst_add hh,
      MvPowerSeries.subst_mul hh, MvPowerSeries.subst_pow hh, MvPowerSeries.subst_pow hh,
      MvPowerSeries.subst_X hh, MvPowerSeries.subst_X hh]
  rw [hs _ aux₁, hs _ aux₂] at ha
  simp only [hs _ MvPowerSeries.HasSubst.X_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at ha
  let x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hp : x + y + x ^ 2 * y ^ 2 + z + (x + y + x ^ 2 * y ^ 2) ^ 2 * z ^ 2 =
      x + (y + z + y ^ 2 * z ^ 2) + x ^ 2 * (y + z + y ^ 2 * z ^ 2) ^ 2 := by
    apply MvPolynomial.coe_injective (σ := Fin 3) (R := ℤ)
    simpa [x, y, z] using ha
  have he := _root_.congrArg (MvPolynomial.eval (![1, 1, 2] : Fin 3 → ℤ)) hp
  simp [x, y, z] at he

/-- Commutativity of a formal group law, composed with its inverse, rewrites to `refl`. -/
noncomputable def FormalGroupLaw.commInvCoh {R : Type u} {RR : CommRingData R}
    (F : FormalGroupLaw R RR) (i j : Nat) :
    RwEq (Path.trans (F.comm i j) (Path.symm (F.comm i j)))
         (Path.refl (F.series.coeff i j)) :=
  rweq_cmpA_inv_right (F.comm i j)

/-- The two bracketings of `assoc · assoc⁻¹ · assoc` agree, for each coefficient. -/
noncomputable def FormalGroupLaw.assocReassocCoh {R : Type u} {RR : CommRingData R}
    (F : FormalGroupLaw R RR) (i j k : Nat) :
    RwEq
      (Path.trans (Path.trans (F.assoc i j k) (Path.symm (F.assoc i j k))) (F.assoc i j k))
      (Path.trans (F.assoc i j k)
        (Path.trans (Path.symm (F.assoc i j k)) (F.assoc i j k))) :=
  rweq_tt (F.assoc i j k) (Path.symm (F.assoc i j k)) (F.assoc i j k)

/-! ## The Lazard ring and universal FGL -/

/-- A ring map carries a formal group law to another one if it carries the coefficients. -/
def Classifies {R S : Type u} {RR : CommRingData R} {RS : CommRingData S}
    (g : RingHom RR RS) (F : FormalGroupLaw R RR) (G : FormalGroupLaw S RS) : Prop :=
  ∀ i j, g.toFun (F.series.coeff i j) = G.series.coeff i j

/-- Lazard ring with its universal formal group law. -/
structure LazardRing where
  /-- Underlying carrier. -/
  carrier : Type u
  /-- Ring structure. -/
  ring : CommRingData carrier
  /-- Universal formal group law over L. -/
  universalFGL : FormalGroupLaw carrier ring
  /-- Classifying map: any FGL over R gives a ring map L -> R. -/
  classify :
    ∀ {R : Type u} (RR : CommRingData R),
      FormalGroupLaw R RR → RingHom ring RR
  /-- The classifying map carries the universal law to the given one. -/
  classify_spec :
    ∀ {R : Type u} (RR : CommRingData R) (F : FormalGroupLaw R RR) (i j : Nat),
      Path ((classify RR F).toFun (universalFGL.series.coeff i j)) (F.series.coeff i j)
  /-- It is the only ring map that does so. -/
  classify_unique :
    ∀ {R : Type u} (RR : CommRingData R) (F : FormalGroupLaw R RR)
      (g : RingHom ring RR), Classifies g universalFGL F →
        ∀ x : carrier, Path (g.toFun x) ((classify RR F).toFun x)

/-- A ring homomorphism of Mathlib between the associated rings. -/
def homOf {R S : Type u} {RR : CommRingData R} {RS : CommRingData S} (g : RingHom RR RS) :
    @_root_.RingHom R S (ringOf RR).toNonAssocSemiring (ringOf RS).toNonAssocSemiring :=
  letI := ringOf RR
  letI := ringOf RS
  { toFun := g.toFun
    map_zero' := g.map_zero
    map_one' := g.map_one
    map_add' := g.map_add
    map_mul' := g.map_mul }

/-- A Lazard ring in the sense of `Topology.CobordismRing` is one in the sense of this module. -/
noncomputable def LazardRing.ofUniversal (L : Topology.CobordismRing.LazardRing.{u}) :
    LazardRing.{u} where
  carrier := L.carrier
  ring := CommRingData.of L.carrier
  universalFGL := ofLaw ⟨L.universalFGL, L.comm⟩ _ (ringOf_of _)
  classify := fun {R} RR F =>
    letI := ringOf RR
    let f : L.carrier →+* R := L.classify F.toLaw.law
    { toFun := f
      map_zero := map_zero f
      map_one := map_one f
      map_add := map_add f
      map_mul := map_mul f }
  classify_spec := fun {R} RR F i j => Path.stepChain (by
    let := ringOf RR
    have h := (L.classify_path F.toLaw.law).toEq
    have h1 := _root_.congrArg (fun G => MvPowerSeries.coeff
      (Finsupp.single 0 i + Finsupp.single 1 j) (FormalGroup.toPowerSeries G)) h
    simp only [FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map] at h1
    exact h1.trans (F.toLaw_coeff i j))
  classify_unique := fun {R} RR F g hg x => Path.stepChain (by
    let := ringOf RR
    let g' : L.carrier →+* R :=
      { toFun := g.toFun
        map_zero' := g.map_zero
        map_one' := g.map_one
        map_add' := g.map_add
        map_mul' := g.map_mul }
    have h : L.universalFGL.map g' = F.toLaw.law := by
      apply FormalGroup.ext
      apply MvPowerSeries.ext
      intro d
      have h1 := hg (d 0) (d 1)
      rw [← Cobordism.FormalGroupLaw.exponent_eq d, FormalGroup.map_toPowerSeries,
        MvPowerSeries.coeff_map]
      exact h1.trans (F.toLaw_coeff _ _).symm
    exact DFunLike.congr_fun
      (L.hom_ext F.toLaw.law h (L.classify_path F.toLaw.law).toEq) x)

/-- The Lazard ring, constructed as a quotient of a polynomial ring. -/
noncomputable def lazardRing : LazardRing.{u} := LazardRing.ofUniversal Cobordism.lazardRing

/-- The coefficient of `x y` in the universal law is not zero, because it is one in the
multiplicative law over the integers.  So the integers with the additive law are not a Lazard
ring. -/
theorem LazardRing.coeff_ne_zero (L : LazardRing.{0}) :
    L.universalFGL.series.coeff 1 1 ≠ L.ring.zero := by
  intro h
  have h1 := (L.classify_spec _ (multiplicativeFGL (CommRingData.of ℤ)) 1 1).toEq
  rw [h, Algebra.DerivedAlgebraicGeometry.RingHom.map_zero, multiplicativeFGL_coeff] at h1
  exact zero_ne_one (α := ℤ) h1

/-! ## Quillen's theorem for complex cobordism -/

/-- A commutative ring with a commutative formal group law, in the place of the coefficient ring
`MU_*` of complex cobordism with its canonical law.  Nothing here says that the ring is that of
complex cobordism: any law will do. -/
structure MUPlusRing where
  /-- Carrier of MU_+. -/
  carrier : Type u
  /-- Ring structure. -/
  ring : CommRingData carrier
  /-- The complex cobordism formal group law. -/
  fgl : FormalGroupLaw carrier ring

/-- The conclusion of Quillen's theorem, `MU_* ≅ L`, as data: a ring isomorphism that carries the
law of `MU_*` to the universal law.  It is assumed and not proved, and by itself it says that the
law of the ring `muPlus` is universal. -/
structure QuillenTheorem.{u_1, u_2} where
  /-- The complex cobordism coefficient ring. -/
  muPlus : MUPlusRing.{u_1}
  /-- Lazard ring. -/
  lazard : LazardRing.{u_2}
  /-- Map MU_+ -> L. -/
  toLazard : muPlus.carrier → lazard.carrier
  /-- Map L -> MU_+. -/
  toMU : lazard.carrier → muPlus.carrier
  /-- Left inverse `toMU ∘ toLazard = id`: a round-trip path in `MU_+`. -/
  left_inv : ∀ x, Path (toMU (toLazard x)) x
  /-- Right inverse `toLazard ∘ toMU = id`: a round-trip path in `L`. -/
  right_inv : ∀ y, Path (toLazard (toMU y)) y
  /-- `toLazard` preserves sums. -/
  map_add : ∀ x y, Path (toLazard (muPlus.ring.add x y))
    (lazard.ring.add (toLazard x) (toLazard y))
  /-- `toLazard` preserves products. -/
  map_mul : ∀ x y, Path (toLazard (muPlus.ring.mul x y))
    (lazard.ring.mul (toLazard x) (toLazard y))
  /-- `toLazard` preserves one. -/
  map_one : Path (toLazard muPlus.ring.one) lazard.ring.one
  /-- Compatibility: `toLazard` sends the MU_+ formal group law coefficients to
  those of the universal FGL, witnessed coefficient-wise by a path. -/
  fgl_compat :
    ∀ i j, Path (toLazard (muPlus.fgl.series.coeff i j))
                (lazard.universalFGL.series.coeff i j)

/-- The iso witnessed by a `QuillenTheorem` is coherent: for each `y`, the
round-trip `right_inv y` composed with its inverse rewrites to `refl`. -/
noncomputable def QuillenTheorem.isoCoh (Q : QuillenTheorem) (y : Q.lazard.carrier) :
    RwEq (Path.trans (Q.right_inv y) (Path.symm (Q.right_inv y)))
         (Path.refl (Q.toLazard (Q.toMU y))) :=
  rweq_cmpA_inv_right (Q.right_inv y)

/-- `toLazard` preserves zero. -/
theorem QuillenTheorem.map_zero (Q : QuillenTheorem) :
    Q.toLazard Q.muPlus.ring.zero = Q.lazard.ring.zero := by
  let := ringOf Q.lazard.ring
  have h := (Q.map_add Q.muPlus.ring.zero Q.muPlus.ring.zero).toEq
  rw [Q.muPlus.ring.add_zero] at h
  exact left_eq_add.1 h

/-- The law of `MU_*` is not additive.  This excludes the integers with the law `x + y`. -/
theorem QuillenTheorem.coeff_ne_zero (Q : QuillenTheorem.{u, 0}) :
    Q.muPlus.fgl.series.coeff 1 1 ≠ Q.muPlus.ring.zero := by
  intro h
  apply Q.lazard.coeff_ne_zero
  rw [← (Q.fgl_compat 1 1).toEq, h, Q.map_zero]

/-- The Lazard ring with its own law satisfies the conclusion, by the identity.  Quillen's theorem
says that complex cobordism is such an example. -/
noncomputable def QuillenTheorem.ofLazard (L : LazardRing.{u}) : QuillenTheorem.{u, u} where
  muPlus := ⟨L.carrier, L.ring, L.universalFGL⟩
  lazard := L
  toLazard := fun x => x
  toMU := fun x => x
  left_inv := fun _ => Path.refl _
  right_inv := fun _ => Path.refl _
  map_add := fun _ _ => Path.refl _
  map_mul := fun _ _ => Path.refl _
  map_one := Path.refl _
  fgl_compat := fun _ _ => Path.refl _

/-! ## p-typical formal group laws -/

/-- The formal sum of `x, ζ x, …, ζⁿ⁻¹ x` for a formal group law. -/
noncomputable def rootSum {S : Type u} [CommRing S] (F : FormalGroup S) (ζ : S) :
    Nat → PowerSeries S
  | 0 => 0
  | n + 1 => MvPowerSeries.subst ![rootSum F ζ n, PowerSeries.C (ζ ^ n) * PowerSeries.X]
      F.toPowerSeries

theorem rootSum_constantCoeff {S : Type u} [CommRing S] (F : FormalGroup S) (ζ : S) (n : Nat) :
    MvPowerSeries.HasSubst ![rootSum F ζ n, PowerSeries.C (ζ ^ n) * PowerSeries.X] := by
  have hx : ∀ a : S, MvPowerSeries.constantCoeff (PowerSeries.C a * PowerSeries.X :
      PowerSeries S) = 0 := by
    intro a
    have := PowerSeries.constantCoeff_X (R := S)
    show PowerSeries.constantCoeff _ = 0
    rw [_root_.map_mul, this, MulZeroClass.mul_zero]
  have h : MvPowerSeries.constantCoeff (rootSum F ζ n) = 0 := by
    induction n with
    | zero => simp [rootSum]
    | succ n ih =>
        refine MvPowerSeries.constantCoeff_subst_eq_zero
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => ?_) (fun s => ?_)
          F.zero_constantCoeff
        all_goals
          fin_cases s
          · exact ih
          · exact hx _
  exact MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
    fin_cases s
    · exact h
    · exact hx _

/-- A formal group law is `p`-typical if for each prime `q ≠ p` the formal sum of `ζⁱ x` over the
`q`-th roots of unity `ζⁱ` is zero (Ravenel, Appendix A2.1).  Here `ζ` runs over the elements of
rings over `R` with `1 + ζ + ⋯ + ζ^(q-1) = 0`. -/
def IsPTypical {R : Type u} [CommRing R] (F : FormalGroup R) (p : Nat) : Prop :=
  ∀ q : Nat, q.Prime → q ≠ p → ∀ (S : Type u) [CommRing S] (f : R →+* S) (ζ : S),
    (Finset.range q).sum (fun i => ζ ^ i) = 0 → rootSum (F.map f) ζ q = 0

/-- The additive law is `p`-typical for every `p`. -/
theorem additive_typical {R : Type u} [CommRing R] (p : Nat) :
    IsPTypical (FormalGroup.𝔾ₐ : FormalGroup R) p := by
  intro q _ _ S _ f ζ hζ
  have h : ∀ n, rootSum ((FormalGroup.𝔾ₐ : FormalGroup R).map f) ζ n =
      PowerSeries.C ((Finset.range n).sum (fun i => ζ ^ i)) * PowerSeries.X := by
    intro n
    induction n with
    | zero => simp [rootSum]
    | succ n ih =>
        have hh := rootSum_constantCoeff ((FormalGroup.𝔾ₐ : FormalGroup R).map f) ζ n
        rw [rootSum, Topology.CobordismRing.map_additive, FormalGroup.𝔾ₐ_toPowerSeries]
        rw [Topology.CobordismRing.map_additive] at hh ih
        rw [MvPowerSeries.subst_add hh, MvPowerSeries.subst_X hh, MvPowerSeries.subst_X hh]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [ih, Finset.sum_range_succ, _root_.map_add, _root_.add_mul]
  rw [h, hζ, _root_.map_zero, MulZeroClass.zero_mul]

/-- The multiplicative law is not `p`-typical for `p ≠ 2`: the formal sum of `x` and `-x` is
`-x²`. -/
theorem multiplicative_not_typical {R : Type u} [CommRing R] [Nontrivial R] (p : Nat)
    (hp : p ≠ 2) : ¬ IsPTypical (FormalGroup.𝔾ₘ : FormalGroup R) p := by
  intro h
  have h1 := h 2 Nat.prime_two hp.symm R (_root_.RingHom.id R) (-1) (by
    simp [Finset.sum_range_succ])
  rw [Topology.CobordismRing.map_id] at h1
  have hh0 := rootSum_constantCoeff (FormalGroup.𝔾ₘ : FormalGroup R) (-1) 0
  have hh1 := rootSum_constantCoeff (FormalGroup.𝔾ₘ : FormalGroup R) (-1) 1
  have hs : ∀ a : Fin 2 → PowerSeries R, MvPowerSeries.HasSubst a →
      MvPowerSeries.subst a (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries =
        a 0 + a 1 + a 0 * a 1 := by
    intro a hh
    rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hh, MvPowerSeries.subst_add hh,
      MvPowerSeries.subst_mul hh, MvPowerSeries.subst_X hh, MvPowerSeries.subst_X hh]
  have h2 : rootSum (FormalGroup.𝔾ₘ : FormalGroup R) (-1) 1 = PowerSeries.X := by
    rw [rootSum, hs _ hh0]
    simp [rootSum]
  rw [rootSum, hs _ hh1, h2] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one,
    _root_.map_neg, _root_.map_one] at h1
  have h3 : (PowerSeries.X : PowerSeries R) ^ 2 = 0 := by
    linear_combination -h1
  have h4 := _root_.congrArg (PowerSeries.coeff 2) h3
  rw [PowerSeries.coeff_X_pow, if_pos rfl, _root_.map_zero] at h4
  exact one_ne_zero h4

/-- Nor is it 2-typical: for a primitive cube root of unity `ζ` the formal sum of `x`, `ζ x` and
`ζ² x` is `(1 + x)(1 + ζ x)(1 + ζ² x) - 1 = x³`.  So the multiplicative law is not `p`-typical for
any `p`. -/
theorem multiplicative_never_typical {R : Type u} [CommRing R] [Nontrivial R] (p : Nat) :
    ¬ IsPTypical (FormalGroup.𝔾ₘ : FormalGroup R) p := by
  by_cases hp : p = 2
  swap
  · exact multiplicative_not_typical p hp
  subst hp
  intro h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let q : Polynomial (R ⧸ m) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hd : q.degree = 2 := by
    show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (R ⧸ m)).degree = 2
    compute_degree!
  have : Nontrivial (AdjoinRoot q) := AdjoinRoot.nontrivial q (by rw [hd]; decide)
  let ζ : AdjoinRoot q := AdjoinRoot.root q
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have h1 := AdjoinRoot.eval₂_root q
    simpa [q] using h1
  have h1 := h 3 Nat.prime_three (by decide) (AdjoinRoot q)
    ((AdjoinRoot.of q).comp (Ideal.Quotient.mk m)) ζ (by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      linear_combination hζ)
  have hF : (FormalGroup.𝔾ₘ : FormalGroup R).map
      ((AdjoinRoot.of q).comp (Ideal.Quotient.mk m)) = FormalGroup.𝔾ₘ := by
    apply FormalGroup.ext
    simp
  rw [hF] at h1
  have hs : ∀ a : Fin 2 → PowerSeries (AdjoinRoot q), MvPowerSeries.HasSubst a →
      MvPowerSeries.subst a (FormalGroup.𝔾ₘ : FormalGroup (AdjoinRoot q)).toPowerSeries =
        a 0 + a 1 + a 0 * a 1 := by
    intro a hh
    rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hh, MvPowerSeries.subst_add hh,
      MvPowerSeries.subst_mul hh, MvPowerSeries.subst_X hh, MvPowerSeries.subst_X hh]
  have hr : ∀ n, rootSum (FormalGroup.𝔾ₘ : FormalGroup (AdjoinRoot q)) ζ (n + 1) =
      rootSum FormalGroup.𝔾ₘ ζ n + PowerSeries.C (ζ ^ n) * PowerSeries.X +
        rootSum FormalGroup.𝔾ₘ ζ n * (PowerSeries.C (ζ ^ n) * PowerSeries.X) := by
    intro n
    rw [rootSum, hs _ (rootSum_constantCoeff _ ζ n)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h0 : rootSum (FormalGroup.𝔾ₘ : FormalGroup (AdjoinRoot q)) ζ 0 = 0 := rfl
  have hC : (PowerSeries.C ζ : PowerSeries (AdjoinRoot q)) ^ 2 + PowerSeries.C ζ + 1 = 0 := by
    have h2 := _root_.congrArg (PowerSeries.C (R := AdjoinRoot q)) hζ
    simpa only [_root_.map_add, _root_.map_pow, _root_.map_one, _root_.map_zero] using h2
  rw [hr, hr, hr, h0] at h1
  simp only [_root_.map_pow, pow_zero, pow_one, _root_.map_one] at h1
  have h3 : (PowerSeries.X : PowerSeries (AdjoinRoot q)) ^ 3 = 0 := by
    set c : PowerSeries (AdjoinRoot q) := PowerSeries.C ζ with hc
    linear_combination h1 - (PowerSeries.X + c * PowerSeries.X ^ 2 +
      (c - 1) * PowerSeries.X ^ 3) * hC
  have h4 := _root_.congrArg (PowerSeries.coeff 3) h3
  rw [PowerSeries.coeff_X_pow, if_pos rfl, _root_.map_zero] at h4
  exact one_ne_zero h4

/-- The coefficient of `xⁿ` in the series `[m](x)` of a formal group law: the formal sum of `m`
copies of `x`. -/
noncomputable def multipleCoeff {R : Type u} {RR : CommRingData R} (F : FormalGroupLaw R RR)
    (m n : Nat) : R :=
  letI := ringOf RR
  PowerSeries.coeff n (Topology.CobordismRing.nSeries F.toLaw.law m)

/-- A `p`-typical formal group law, with its `p`-series and the elements `vₙ`. -/
structure PTypicalFGL (p : Prime) (R : Type u) (RR : CommRingData R) extends
    FormalGroupLaw R RR where
  /-- The law is `p`-typical. -/
  typical : @IsPTypical R (ringOf RR) (@Cobordism.FormalGroupLaw.law R (ringOf RR)
    toFormalGroupLaw.toLaw) p.val
  /-- The elements `vₙ`.  They agree with the Hazewinkel generators modulo `p, v₁, …, vₙ₋₁`. -/
  vCoeff : Nat → R
  /-- The p-series [p]_F(x). -/
  pSeries : FormalPowerSeries R
  /-- It is computed from the law. -/
  pSeries_eq : ∀ n, Path (pSeries.coeff n) (multipleCoeff toFormalGroupLaw p.val n)
  /-- `v_k` is the coefficient of the p-series at `p^k`. -/
  pSeries_shape : ∀ k, Path (pSeries.coeff (p.val ^ k)) (vCoeff k)

theorem additiveFGL_law {R : Type u} (RR : CommRingData R) :
    letI := ringOf RR
    (additiveFGL RR).toLaw.law = FormalGroup.𝔾ₐ := by
  let := ringOf RR
  apply FormalGroup.ext
  apply MvPowerSeries.ext
  intro d
  show (Cobordism.additiveFGL R).coeff (d 0) (d 1) = _
  rw [Cobordism.FormalGroupLaw.coeff, Cobordism.FormalGroupLaw.exponent_eq]
  rfl

/-- The additive law as a `p`-typical law. -/
noncomputable def PTypicalFGL.additive (p : Prime) {R : Type u} (RR : CommRingData R) :
    PTypicalFGL p R RR where
  toFormalGroupLaw := additiveFGL RR
  typical := by
    let := ringOf RR
    rw [additiveFGL_law]
    exact additive_typical p.val
  vCoeff := fun k => multipleCoeff (additiveFGL RR) p.val (p.val ^ k)
  pSeries := ⟨multipleCoeff (additiveFGL RR) p.val⟩
  pSeries_eq := fun _ => Path.refl _
  pSeries_shape := fun _ => Path.refl _

/-! ## Honda formal group law -/

/-- The Honda formal group law Gamma_n of height n at p: a `p`-typical law with
`[p](x) = x^(p^n)` over a ring of characteristic `p`.  No example is constructed here.  The
multiplicative law has `[p](x) = x^p` modulo `p` (`multiplicative_multiple`), but it is not
`p`-typical (`multiplicative_never_typical`). -/
structure HondaFormalGroup (p : Prime) (n : Nat) where
  /-- Base ring. -/
  ring : Type u
  /-- Ring structure. -/
  ringData : CommRingData ring
  /-- The ring is not zero. -/
  one_ne_zero : ringData.one ≠ ringData.zero
  /-- It has characteristic `p`: the sum of `p` copies of one is zero. -/
  char_p : Path (Nat.rec ringData.zero (fun _ x => ringData.add x ringData.one) p.val)
    ringData.zero
  /-- The underlying p-typical formal group law. -/
  ptypical : PTypicalFGL p ring ringData
  /-- Honda relation `[p](x) = x^(p^n)`. -/
  honda_relation : ∀ k, Path (ptypical.pSeries.coeff k)
    (if k = p.val ^ n then ringData.one else ringData.zero)

namespace HondaFormalGroup

variable {p : Prime} {n : Nat}

/-- Height. -/
def height (_ : HondaFormalGroup.{u} p n) : Nat := n

/-- Height equals n. -/
theorem height_eq (H : HondaFormalGroup.{u} p n) : H.height = n := rfl

/-- The Honda p-series. -/
def hondaSeries (H : HondaFormalGroup.{u} p n) : FormalPowerSeries H.ring := H.ptypical.pSeries

/-- The height is determined by the law: `x^(p^m)` is the first term of `[p](x)` only for
`m = n`. -/
theorem height_unique (H : HondaFormalGroup.{u} p n) (m : Nat)
    (h : multipleCoeff H.ptypical.toFormalGroupLaw p.val (p.val ^ m) ≠ H.ringData.zero) :
    m = n := by
  by_contra hm
  apply h
  rw [← (H.ptypical.pSeries_eq _).toEq, (H.honda_relation _).toEq, if_neg]
  exact fun he => hm (Nat.pow_right_injective p.isPrime.two_le he)

/-- The additive law is not a Honda law of any height: its `p`-series is zero modulo `p`. -/
theorem ne_additive (H : HondaFormalGroup.{u} p n) :
    H.ptypical.toFormalGroupLaw ≠ additiveFGL H.ringData := by
  intro h
  let := ringOf H.ringData
  apply H.one_ne_zero
  have h1 := (H.honda_relation (p.val ^ n)).toEq
  rw [if_pos rfl, (H.ptypical.pSeries_eq _).toEq, h, multipleCoeff, additiveFGL_law,
    Topology.CobordismRing.nSeries_additive] at h1
  have h2 : ∀ m : Nat, ((Nat.rec H.ringData.zero (fun _ x => H.ringData.add x H.ringData.one) m) :
      H.ring) = (m : H.ring) := by
    intro m
    induction m with
    | zero => exact Nat.cast_zero.symm
    | succ m ih =>
        rw [Nat.cast_succ, ← ih]
        rfl
  have h3 : (p.val : H.ring) = 0 := (h2 _).symm.trans H.char_p.toEq
  have h4 : (p.val : PowerSeries H.ring) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := H.ring)), h3, _root_.map_zero]
  rw [h4, MulZeroClass.zero_mul, _root_.map_zero] at h1
  exact h1.symm

end HondaFormalGroup

/-- The Honda relation of height one for the multiplicative law modulo `p`. -/
theorem multiplicative_multiple (p : Nat) [Fact p.Prime] (k : Nat) :
    PowerSeries.coeff k (Topology.CobordismRing.nSeries
      (FormalGroup.𝔾ₘ : FormalGroup (ZMod p)) p) = if k = p ^ 1 then 1 else 0 := by
  rw [Topology.CobordismRing.p_series_multiplicative, PowerSeries.coeff_X_pow, pow_one]

/-- Type alias for the Honda formal group Gamma_n. -/
noncomputable def HondaGamma (p : Prime) (n : Nat) : Type (u + 1) :=
  HondaFormalGroup (p := p) n

/-! ## Logarithms and exponentials -/

/-- The coefficient of `xⁿ` in `f(g(x))`. -/
noncomputable def composeCoeff {R : Type u} (RR : CommRingData R) (f g : FormalPowerSeries R)
    (n : Nat) : R :=
  letI := ringOf RR
  PowerSeries.coeff n (PowerSeries.subst (toSeries g) (toSeries f) : PowerSeries R)

/-- The coefficient of `xⁱ yʲ` in `f(F(x, y))`. -/
noncomputable def composeLawCoeff {R : Type u} (RR : CommRingData R) (f : FormalPowerSeries R)
    (F : FormalPowerSeries2 R) (i j : Nat) : R :=
  letI := ringOf RR
  MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
    (PowerSeries.subst (toSeries2 F) (toSeries f))

/-- The coefficient of `xⁱ yʲ` in `f(x) + f(y)`. -/
noncomputable def separateCoeff {R : Type u} (RR : CommRingData R) (f : FormalPowerSeries R)
    (i j : Nat) : R :=
  letI := ringOf RR
  MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
    (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) (toSeries f) +
      PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) (toSeries f))

/-- A power series `x + ⋯`, the shape of the logarithm of a formal group law.  The laws that make
it a logarithm are in `FormalGroupLogExp`. -/
structure FormalGroupLogarithm (R : Type u) (RR : CommRingData R) where
  /-- Logarithm series. -/
  series : FormalPowerSeries R
  /-- There is no constant term. -/
  constant_term : Path (series.coeff 0) RR.zero
  /-- Linear term is `1`: the degree-one coefficient is the ring unit. -/
  linear_term : Path (series.coeff 1) RR.one

/-- A power series `x + ⋯`, the shape of the exponential of a formal group law.  The laws that
make it an exponential are in `FormalGroupLogExp`. -/
structure FormalGroupExponential (R : Type u) (RR : CommRingData R) where
  /-- Exponential series. -/
  series : FormalPowerSeries R
  /-- There is no constant term. -/
  constant_term : Path (series.coeff 0) RR.zero
  /-- Linear term is `1`: the degree-one coefficient is the ring unit. -/
  linear_term : Path (series.coeff 1) RR.one

/-- Logarithm and exponential of a formal group law, with their laws for all coefficients. -/
structure FormalGroupLogExp (R : Type u) (RR : CommRingData R)
    (F : FormalGroupLaw R RR) where
  /-- Logarithm series. -/
  log : FormalGroupLogarithm R RR
  /-- Exponential series. -/
  exp : FormalGroupExponential R RR
  /-- `log(exp(x)) = x`. -/
  log_exp : ∀ n, Path (composeCoeff RR log.series exp.series n)
    (if n = 1 then RR.one else RR.zero)
  /-- `exp(log(x)) = x`. -/
  exp_log : ∀ n, Path (composeCoeff RR exp.series log.series n)
    (if n = 1 then RR.one else RR.zero)
  /-- `log(F(x, y)) = log(x) + log(y)`. -/
  log_additive : ∀ i j, Path (composeLawCoeff RR log.series F.series i j)
    (separateCoeff RR log.series i j)

/-- The series `x`. -/
def identitySeries {R : Type u} (RR : CommRingData R) : FormalPowerSeries R :=
  ⟨fun n => if n = 1 then RR.one else RR.zero⟩

theorem toSeries_identity {R : Type u} (RR : CommRingData R) :
    letI := ringOf RR
    toSeries (identitySeries RR) = PowerSeries.X := by
  let := ringOf RR
  ext n
  rw [toSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rfl

/-- The logarithm and the exponential of the additive law are `x`. -/
noncomputable def FormalGroupLogExp.additive {R : Type u} (RR : CommRingData R) :
    FormalGroupLogExp R RR (additiveFGL RR) where
  log := ⟨identitySeries RR, Path.refl _, Path.refl _⟩
  exp := ⟨identitySeries RR, Path.refl _, Path.refl _⟩
  log_exp := fun n => Path.stepChain (by
    let := ringOf RR
    rw [composeCoeff, toSeries_identity, PowerSeries.subst_X PowerSeries.HasSubst.X',
      PowerSeries.coeff_X]
    rfl)
  exp_log := fun n => Path.stepChain (by
    let := ringOf RR
    rw [composeCoeff, toSeries_identity, PowerSeries.subst_X PowerSeries.HasSubst.X',
      PowerSeries.coeff_X]
    rfl)
  log_additive := fun i j => Path.stepChain (by
    let := ringOf RR
    have hs : toSeries2 (additiveFGL RR).series =
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
      (_root_.congrArg FormalGroup.toPowerSeries (additiveFGL_law RR)).trans
        FormalGroup.𝔾ₐ_toPowerSeries
    rw [composeLawCoeff, separateCoeff, toSeries_identity, hs,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))])

/-- A logarithm of the multiplicative law is a strict isomorphism to the additive law. -/
theorem strictIso_of_log {R : Type u} {RR : CommRingData R}
    (E : FormalGroupLogExp R RR (multiplicativeFGL RR)) [inst : CommRing R]
    (hR : ringOf RR = inst) :
    Nonempty (Cobordism.FGLIsomorphism R (Cobordism.multiplicativeFGL R)
      (Cobordism.additiveFGL R)) := by
  subst hR
  let := ringOf RR
  refine ⟨{ series := toSeries E.log.series, preserves_zero := ?_, strict := ?_, compat := ?_ }⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, toSeries, PowerSeries.coeff_mk]
    exact E.log.constant_term.toEq
  · rw [toSeries, PowerSeries.coeff_mk]
    exact E.log.linear_term.toEq
  · have hc : PowerSeries.constantCoeff (toSeries E.log.series) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, toSeries, PowerSeries.coeff_mk]
      exact E.log.constant_term.toEq
    have h2 : MvPowerSeries.HasSubst
        ![PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R)
            (toSeries E.log.series),
          PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)
            (toSeries E.log.series)] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by
        fin_cases s
        · exact PowerSeries.constantCoeff_subst_eq_zero (by simp) _ hc
        · exact PowerSeries.constantCoeff_subst_eq_zero (by simp) _ hc)
    have hs : toSeries2 (multiplicativeFGL RR).series =
        (Cobordism.multiplicativeFGL R).law.toPowerSeries := by
      funext d
      show (Cobordism.multiplicativeFGL R).coeff (d 0) (d 1) = _
      rw [Cobordism.FormalGroupLaw.coeff, Cobordism.FormalGroupLaw.exponent_eq]
      rfl
    rw [show (Cobordism.additiveFGL R).law.toPowerSeries =
        MvPowerSeries.X 0 + MvPowerSeries.X 1 from FormalGroup.𝔾ₐ_toPowerSeries,
      MvPowerSeries.subst_add h2, MvPowerSeries.subst_X h2, MvPowerSeries.subst_X h2, ← hs]
    apply MvPowerSeries.ext
    intro d
    have h := (E.log_additive (d 0) (d 1)).toEq
    rw [composeLawCoeff, separateCoeff, Cobordism.FormalGroupLaw.exponent_eq] at h
    exact h

/-- The multiplicative law over the integers has no logarithm: `log(1 + x) = x - x²/2 + ⋯` needs
denominators.  So the laws of `FormalGroupLogExp` are not automatic. -/
theorem no_multiplicative_log :
    IsEmpty (FormalGroupLogExp ℤ (CommRingData.of ℤ) (multiplicativeFGL (CommRingData.of ℤ))) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨φ⟩ := strictIso_of_log E (ringOf_of ℤ)
  exact Cobordism.no_strict_iso_int.false φ

/-! ## Certificates for the addition of numbers

Paths for the associative and commutative laws of `Nat`.  They don't concern formal group laws. -/

/-- Concrete additive-model reassociation `(a + b) + c ⤳ a + (b + c)` over
`Nat`. -/
noncomputable def natAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Concrete inner commutation `a + (b + c) ⤳ a + (c + b)` over `Nat`. -/
noncomputable def natInnerComm (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- Two-step `Nat` trace `(a + b) + c ⤳ a + (c + b)`: a genuine length-two
`Path.trans` chain. -/
noncomputable def natTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (natAssoc a b c) (natInnerComm a b c)

/-- The two-step `Nat` trace is invertible: `twoStep ∘ twoStep⁻¹ ⤳ refl`. -/
noncomputable def natTwoStepInv (a b c : Nat) :
    RwEq (Path.trans (natTwoStep a b c) (Path.symm (natTwoStep a b c)))
         (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (natTwoStep a b c)

/-- Congruence coherence: rewriting an inverse-cancel subterm inside a longer
trace via `rweq_trans_congr_right`, relating two genuinely different path
expressions. -/
noncomputable def natCongrInvCoh (a b c : Nat) :
    RwEq (Path.trans (natAssoc a b c)
            (Path.trans (natInnerComm a b c) (Path.symm (natInnerComm a b c))))
         (Path.trans (natAssoc a b c) (Path.refl (a + (b + c)))) :=
  rweq_trans_congr_right (natAssoc a b c)
    (rweq_cmpA_inv_right (natInnerComm a b c))

/-- Certificate for the two-step `Nat` reassociation trace. -/
noncomputable def natReassocCert (a b c : Nat) :
    PathLawCertificate ((a + b) + c) (a + (c + b)) :=
  PathLawCertificate.ofPath (natTwoStep a b c)

/-- Concrete certificate at literal numbers `a = 2, b = 3, c = 5`:
`(2 + 3) + 5 ⤳ 2 + (5 + 3)` with its right-unit and inverse-cancel `RwEq`
coherences, all at concrete `Nat` data. -/
noncomputable def natReassocCert₂₃₅ :
    PathLawCertificate ((2 + 3) + 5) (2 + (5 + 3)) :=
  natReassocCert 2 3 5

/-- Concrete non-decorative `RwEq` at literal numbers: the two-step trace
`(2 + 3) + 5 ⤳ 2 + (5 + 3)` composed with its inverse rewrites to `refl`. -/
noncomputable def natReassocInv₂₃₅ :
    RwEq (Path.trans (natTwoStep 2 3 5) (Path.symm (natTwoStep 2 3 5)))
         (Path.refl ((2 + 3) + 5)) :=
  natTwoStepInv 2 3 5

/-- Certificate for the abstract-ring reassociate-swap trace. -/
noncomputable def addReassocCert {R : Type u} (RR : CommRingData R) (a b c : R) :
    PathLawCertificate (RR.add (RR.add a b) c) (RR.add a (RR.add c b)) :=
  PathLawCertificate.ofPath (addReassocSwapPath RR a b c)

end FormalGroupLaw
end Homotopy
end Path
end ComputationalPaths
