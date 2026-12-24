/-
# Noncommutative Geometry: representations, real structures and deformation quantization

This module extends `NoncommutativeGeomDeep`. The notions of that module (C*-algebras, spectral
triples, Connes' distance, Hochschild and cyclic cochains, equivalence bimodules, Fredholm and
Kasparov modules) have the same names here and are the same objects.

## Key Results

- `GelfandNaimarkRep`: faithful cyclic *-representations; `gelfand_faithful_cyc`: an element is
  determined by its values on the orbit of the cyclic vector
- `DeformationQuantData`: star products `a ⋆ b = ab + ħ B₁(a, b) + …` on a complex algebra
- `poisson_leibniz`, `poisson_leibniz_right` and `poisson_jacobi`: on a commutative algebra the
  first-order commutator is a Poisson bracket
- `heisenbergDeformation`: a star product with `{x, y} = z`

That every C*-algebra has a faithful representation (Gelfand and Naimark) and that every Poisson
bracket has a star product (Kontsevich) isn't proved.

The end of the file restates some constructions in the namespace
`ComputationalPaths.Path.Algebra.NoncommutativeGeometry`, with the number of steps of each path.

## References
- Connes, "Noncommutative Geometry"
- Connes & Marcolli, "Noncommutative Geometry, Quantum Fields and Motives"
- Kontsevich, "Deformation quantization of Poisson manifolds"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Algebra.NoncommutativeGeom
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace RealStructuresQuantization

open ComputationalPaths.Path

universe u v

/-! ## The notions of `NoncommutativeGeomDeep` -/

@[inherit_doc NoncommutativeGeomDeep.CStarAlg]
abbrev CStarAlg := @NoncommutativeGeomDeep.CStarAlg
@[inherit_doc NoncommutativeGeomDeep.SpectralTriple]
abbrev SpectralTriple := @NoncommutativeGeomDeep.SpectralTriple
@[inherit_doc NoncommutativeGeomDeep.PureState]
abbrev PureState := @NoncommutativeGeomDeep.PureState
@[inherit_doc NoncommutativeGeomDeep.HochschildCochain]
abbrev HochschildCochain := @NoncommutativeGeomDeep.HochschildCochain
@[inherit_doc NoncommutativeGeomDeep.CyclicCochain]
abbrev CyclicCochain := @NoncommutativeGeomDeep.CyclicCochain
@[inherit_doc NoncommutativeGeomDeep.Projection]
abbrev Projection := @NoncommutativeGeomDeep.Projection
@[inherit_doc NoncommutativeGeomDeep.MoritaBimod]
abbrev MoritaBimod := @NoncommutativeGeomDeep.MoritaBimod
@[inherit_doc NoncommutativeGeomDeep.NCTorus]
abbrev NCTorus := @NoncommutativeGeomDeep.NCTorus
@[inherit_doc NoncommutativeGeomDeep.TraceData]
abbrev TraceData := @NoncommutativeGeomDeep.TraceData
@[inherit_doc NoncommutativeGeomDeep.FredholmModule]
abbrev FredholmModule := @NoncommutativeGeomDeep.FredholmModule
@[inherit_doc NoncommutativeGeomDeep.KasparovMod]
abbrev KasparovMod := @NoncommutativeGeomDeep.KasparovMod

alias star_quad := NoncommutativeGeomDeep.star_quad
alias star_triple_product := NoncommutativeGeomDeep.star_triple_product
alias star_add_comm := NoncommutativeGeomDeep.star_add_comm
alias norm_star_star := NoncommutativeGeomDeep.norm_star_star
alias cstar_id_star := NoncommutativeGeomDeep.cstar_id_star
alias one_mul_symm := NoncommutativeGeomDeep.one_mul_symm
alias mul_assoc4 := NoncommutativeGeomDeep.mul_assoc4
alias rep_triple_mul := NoncommutativeGeomDeep.rep_triple_mul
alias rep_one_one := NoncommutativeGeomDeep.rep_one_one
alias dirac_selfadj_symm := NoncommutativeGeomDeep.dirac_selfadj_symm
alias rep_zero_dirac := NoncommutativeGeomDeep.rep_zero_dirac
alias dirac_selfadj_chain := NoncommutativeGeomDeep.dirac_selfadj_chain
@[inherit_doc NoncommutativeGeomDeep.connesMetric]
noncomputable abbrev connesMetric := @NoncommutativeGeomDeep.connesMetric
alias connes_refl := NoncommutativeGeomDeep.connes_refl
alias connes_normalized := NoncommutativeGeomDeep.connes_normalized
alias connes_star_one := NoncommutativeGeomDeep.connes_star_one
@[inherit_doc NoncommutativeGeomDeep.hochschild_b]
noncomputable abbrev hochschild_b := @NoncommutativeGeomDeep.hochschild_b
alias hochschild_b_zero := NoncommutativeGeomDeep.hochschild_b_zero
alias hochschild_b_star_comm := NoncommutativeGeomDeep.hochschild_b_star_comm
alias hochschild_b2_eval := NoncommutativeGeomDeep.hochschild_b2_eval
alias hochschild_b2_star_part := NoncommutativeGeomDeep.hochschild_b2_star_part
alias hochschild_b2_involution := NoncommutativeGeomDeep.hochschild_b2_involution
alias cyclic_B_zero := NoncommutativeGeomDeep.cyclic_B_zero
alias cyclic_one_mul := NoncommutativeGeomDeep.cyclic_one_mul
alias cyclic_star_chain := NoncommutativeGeomDeep.cyclic_star_chain
alias proj_star_squared := NoncommutativeGeomDeep.proj_star_squared
alias proj_star_sq_is_proj := NoncommutativeGeomDeep.proj_star_sq_is_proj
alias morita_lAct_triple := NoncommutativeGeomDeep.morita_lAct_triple
alias morita_lAct_one_symm := NoncommutativeGeomDeep.morita_lAct_one_symm
alias morita_ip_double_conj := NoncommutativeGeomDeep.morita_ip_double_conj
alias morita_ip_conj_chain := NoncommutativeGeomDeep.morita_ip_conj_chain
alias morita_compat_one := NoncommutativeGeomDeep.morita_compat_one
alias morita_compat_simplify := NoncommutativeGeomDeep.morita_compat_simplify
alias nctorus_comm_rev := NoncommutativeGeomDeep.nctorus_comm_rev
alias nctorus_star_UV := NoncommutativeGeomDeep.nctorus_star_UV
alias nctorus_star_VU := NoncommutativeGeomDeep.nctorus_star_VU
alias nctorus_star_VU_expanded := NoncommutativeGeomDeep.nctorus_star_VU_expanded
alias nctorus_U_norm := NoncommutativeGeomDeep.nctorus_U_norm
alias spectral_trace_cyclic := NoncommutativeGeomDeep.spectral_trace_cyclic
alias spectral_trace_star := NoncommutativeGeomDeep.spectral_trace_star
alias spectral_trace_linear_chain := NoncommutativeGeomDeep.spectral_trace_linear_chain
alias fredholm_F_triple := NoncommutativeGeomDeep.fredholm_F_triple
alias fredholm_F_quad := NoncommutativeGeomDeep.fredholm_F_quad
alias fredholm_F_rep_prod := NoncommutativeGeomDeep.fredholm_F_rep_prod
alias index_pairing := NoncommutativeGeomDeep.index_pairing
alias index_pairing_idem := NoncommutativeGeomDeep.index_pairing_idem
alias kk_lAct_triple := NoncommutativeGeomDeep.kk_lAct_triple
alias kk_F_triple := NoncommutativeGeomDeep.kk_F_triple
alias kk_F_quad := NoncommutativeGeomDeep.kk_F_quad
alias kk_F_lAct_triple := NoncommutativeGeomDeep.kk_F_lAct_triple
alias kk_F_one := NoncommutativeGeomDeep.kk_F_one
alias kk_one_F_chain := NoncommutativeGeomDeep.kk_one_F_chain
alias kk_rAct_triple := NoncommutativeGeomDeep.kk_rAct_triple
alias star_add_rev := NoncommutativeGeomDeep.star_add_rev
alias cstar_norm_chain := NoncommutativeGeomDeep.cstar_norm_chain
alias norm_star_product_chain := NoncommutativeGeomDeep.norm_star_product_chain
alias full_norm_chain := NoncommutativeGeomDeep.full_norm_chain
alias morita_ip_involution := NoncommutativeGeomDeep.morita_ip_involution
alias morita_full_conj_chain := NoncommutativeGeomDeep.morita_full_conj_chain
alias nctorus_star_rel_chain := NoncommutativeGeomDeep.nctorus_star_rel_chain
alias spectral_rep_one_chain := NoncommutativeGeomDeep.spectral_rep_one_chain

-- ============================================================================
-- Section 13: Gelfand-Naimark Representation Theory
-- ============================================================================

variable (A : CStarAlg.{u})

/-- A faithful *-representation on a Hilbert space with a cyclic vector, as in the construction of
Gelfand, Naimark and Segal. -/
structure GelfandNaimarkRep (A : CStarAlg.{u}) where
  Hilb : Type u
  [normedGroup : NormedAddCommGroup Hilb]
  [innerProduct : InnerProductSpace ℂ Hilb]
  [completeH : CompleteSpace Hilb]
  rep : A.Carrier -> Hilb →L[ℂ] Hilb
  cyc : Hilb
  rep_mul : (a b : A.Carrier) -> (h : Hilb) ->
    Path (rep (A.mul a b) h) (rep a (rep b h))
  rep_add : (a b : A.Carrier) -> (h : Hilb) -> Path (rep (A.add a b) h) (rep a h + rep b h)
  rep_smul : (c : ℂ) -> (a : A.Carrier) -> (h : Hilb) -> Path (rep (c • a) h) (c • rep a h)
  rep_one : (h : Hilb) -> Path (rep A.one h) h
  /-- The involution goes to the adjoint. -/
  rep_star : (a : A.Carrier) -> (h k : Hilb) ->
    Path (inner ℂ (rep (A.star a) h) k) (inner ℂ h (rep a k))
  /-- The orbit of the cyclic vector is dense. -/
  cyclic : Dense (Set.range fun a => rep a cyc)
  /-- Elements with the same operator are equal. -/
  faithful : (a b : A.Carrier) -> (∀ h, rep a h = rep b h) -> Path a b

attribute [instance] GelfandNaimarkRep.normedGroup GelfandNaimarkRep.innerProduct
  GelfandNaimarkRep.completeH

variable (GN : GelfandNaimarkRep A)

-- ============================================================================
-- Theorem 66: Gelfand-Naimark triple product representation
-- ============================================================================
noncomputable def gelfand_rep_triple (a b c : A.Carrier) (h : GN.Hilb) :
    Path (GN.rep (A.mul (A.mul a b) c) h)
         (GN.rep a (GN.rep b (GN.rep c h))) :=
  Path.trans
    (GN.rep_mul (A.mul a b) c h)
    (GN.rep_mul a b (GN.rep c h))

-- ============================================================================
-- Theorem 67: Gelfand-Naimark representation of one*one
-- ============================================================================
noncomputable def gelfand_rep_one_one (h : GN.Hilb) :
    Path (GN.rep (A.mul A.one A.one) h) h :=
  Path.trans
    (GN.rep_mul A.one A.one h)
    (Path.trans
      (congrArg (GN.rep A.one) (GN.rep_one h))
      (GN.rep_one h))

-- ============================================================================
-- Theorem 68: an element is determined by its values on the orbit of the cyclic vector
-- ============================================================================
noncomputable def gelfand_faithful_cyc (a b : A.Carrier)
    (h : ∀ c, GN.rep a (GN.rep c GN.cyc) = GN.rep b (GN.rep c GN.cyc)) : Path a b :=
  GN.faithful a b (fun x => congrFun (Continuous.ext_on GN.cyclic (GN.rep a).continuous
    (GN.rep b).continuous (by
      rintro _ ⟨c, rfl⟩
      exact h c)) x)

/-- The complex numbers act on themselves. -/
noncomputable def complexRep : GelfandNaimarkRep NoncommutativeGeomDeep.complexAlg where
  Hilb := ℂ
  rep := fun (a : ℂ) => a • ContinuousLinearMap.id ℂ ℂ
  cyc := (1 : ℂ)
  rep_mul := fun a b h => Path.stepChain (_root_.mul_assoc (a : ℂ) b h)
  rep_add := fun a b h => Path.stepChain (_root_.add_mul (a : ℂ) b h)
  rep_smul := fun c a h => Path.stepChain (_root_.mul_assoc (c : ℂ) a h)
  rep_one := fun h => Path.stepChain (_root_.one_mul (h : ℂ))
  rep_star := fun (a : ℂ) (h : ℂ) (k : ℂ) => Path.stepChain (by
    show k * Star.star (Star.star a * h) = a * k * Star.star h
    rw [StarMul.star_mul, _root_.star_star]
    ring)
  cyclic := by
    refine dense_univ.mono fun x _ => ⟨x, ?_⟩
    exact _root_.mul_one (x : ℂ)
  faithful := fun a b h => Path.stepChain (by
    have h1 : (a : ℂ) * 1 = b * 1 := h (1 : ℂ)
    rwa [_root_.mul_one, _root_.mul_one] at h1)

-- ============================================================================
-- Section 14: Real/graded data using Sym and Gam
-- ============================================================================

/-- A spectral triple with two commuting involutions `Sym` and `Gam` of its space. For the real
structure `J` and the grading `γ` of a real spectral triple the following is missing: that `J` is
antiunitary with `J² = ±1` and `γ` is unitary, and how they commute with `D` and with the algebra. -/
structure RealGradedData where
  triple : SpectralTriple.{u}
  Sym : triple.HSpace -> triple.HSpace
  Gam : triple.HSpace -> triple.HSpace
  Sym_sq : (h : triple.HSpace) -> Path (Sym (Sym h)) h
  Gam_sq : (h : triple.HSpace) -> Path (Gam (Gam h)) h
  SymGam : (h : triple.HSpace) -> Path (Sym (Gam h)) (Gam (Sym h))

variable (RG : RealGradedData)

-- ============================================================================
-- Theorem 69: Sym quadruple action contracts to identity
-- ============================================================================
noncomputable def real_sym_quad (h : RG.triple.HSpace) :
    Path (RG.Sym (RG.Sym (RG.Sym (RG.Sym h)))) h :=
  Path.trans
    (congrArg RG.Sym (RG.Sym_sq (RG.Sym h)))
    (RG.Sym_sq h)

-- ============================================================================
-- Theorem 70: Gam quadruple action contracts to identity
-- ============================================================================
noncomputable def real_gam_quad (h : RG.triple.HSpace) :
    Path (RG.Gam (RG.Gam (RG.Gam (RG.Gam h)))) h :=
  Path.trans
    (congrArg RG.Gam (RG.Gam_sq (RG.Gam h)))
    (RG.Gam_sq h)

-- ============================================================================
-- Theorem 71: Sym/Gam commutation roundtrip
-- ============================================================================
noncomputable def real_sym_gam_roundtrip (h : RG.triple.HSpace) :
    Path (RG.Sym (RG.Gam h)) (RG.Sym (RG.Gam h)) :=
  Path.trans
    (RG.SymGam h)
    (Path.symm (RG.SymGam h))

-- ============================================================================
-- Theorem 72: Sym commutes with Gam-square simplification
-- ============================================================================
noncomputable def real_sym_after_gam_sq (h : RG.triple.HSpace) :
    Path (RG.Sym (RG.Gam (RG.Gam h))) (RG.Sym h) :=
  congrArg RG.Sym (RG.Gam_sq h)

-- ============================================================================
-- Theorem 73: Gam commutes with Sym-square simplification
-- ============================================================================
noncomputable def real_gam_after_sym_sq (h : RG.triple.HSpace) :
    Path (RG.Gam (RG.Sym (RG.Sym h))) (RG.Gam h) :=
  congrArg RG.Gam (RG.Sym_sq h)

-- ============================================================================
-- Section 15: Deformation Quantization
-- ============================================================================

/-- A formal deformation of the product of a complex algebra `R`: bilinear maps `B₀, B₁, …`, with
`B₀` the product, such that `a ⋆ b = ab + ħ B₁(a, b) + ħ² B₂(a, b) + …` is associative and 1 is its
unit.

`R` is any algebra, for example the smooth functions on a manifold, and needn't be a C*-algebra. The
derivations of a commutative C*-algebra are zero, so there the bracket `poisson` would always be
zero, by `poisson_leibniz`. -/
structure DeformationQuantData (R : Type u) [Ring R] [Algebra ℂ R] where
  /-- The maps `Bₙ`. -/
  coeff : Nat -> R -> R -> R
  coeff_add_left : ∀ n a b c, coeff n (a + b) c = coeff n a c + coeff n b c
  coeff_add_right : ∀ n a b c, coeff n a (b + c) = coeff n a b + coeff n a c
  coeff_smul_left : ∀ n (t : ℂ) a b, coeff n (t • a) b = t • coeff n a b
  coeff_smul_right : ∀ n (t : ℂ) a b, coeff n a (t • b) = t • coeff n a b
  zeroth : (a b : R) -> Path (coeff 0 a b) (a * b)
  /-- 1 is a left unit: the corrections vanish at it. -/
  unit_left : ∀ n a, coeff (n + 1) 1 a = 0
  /-- 1 is a right unit. -/
  unit_right : ∀ n a, coeff (n + 1) a 1 = 0
  /-- The coefficient of `ħⁿ` in `(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)`. -/
  assoc : ∀ n a b c, ∑ p ∈ Finset.antidiagonal n, coeff p.1 (coeff p.2 a b) c =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 a (coeff p.2 b c)

namespace DeformationQuantData

variable {R : Type u} [Ring R] [Algebra ℂ R] (DQ : DeformationQuantData R)

/-- The star product of two elements: the coefficients of a series in `ħ`. -/
def starProd (a b : R) : Nat -> R := fun n => DQ.coeff n a b

/-- The star product of two series in `ħ`. -/
noncomputable def starSeries (f g : Nat -> R) : Nat -> R := fun n =>
  ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, DQ.coeff p.1 (f q.1) (g q.2)

/-- An element as a constant series. -/
def const (a : R) : Nat -> R := fun n => if n = 0 then a else 0

theorem coeff_zero_left (n : Nat) (b : R) : DQ.coeff n 0 b = 0 := by
  have h := DQ.coeff_smul_left n 0 0 b
  rwa [zero_smul, zero_smul] at h

theorem coeff_zero_right (n : Nat) (a : R) : DQ.coeff n a 0 = 0 := by
  have h := DQ.coeff_smul_right n 0 a 0
  rwa [zero_smul, zero_smul] at h

/-- The product of a constant with a series. -/
theorem starSeries_const (a : R) (g : Nat -> R) (n : Nat) :
    DQ.starSeries (const a) g n = ∑ p ∈ Finset.antidiagonal n, DQ.coeff p.1 a (g p.2) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (0, p.2)]
  · rfl
  · rintro ⟨i, j⟩ hq hne
    have hi : i ≠ 0 := by
      rintro rfl
      refine hne (Prod.ext rfl ?_)
      simpa using Finset.mem_antidiagonal.1 hq
    show DQ.coeff p.1 (if i = 0 then a else 0) _ = 0
    rw [if_neg hi, DQ.coeff_zero_left]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (Nat.zero_add _)) h

/-- The star product of two constants has the coefficients `Bₙ(a, b)`. -/
theorem starSeries_const_const (a b : R) :
    DQ.starSeries (const a) (const b) = DQ.starProd a b := by
  funext n
  rw [DQ.starSeries_const, Finset.sum_eq_single (n, 0)]
  · rfl
  · rintro ⟨i, j⟩ hq hne
    have hj : j ≠ 0 := by
      rintro rfl
      refine hne (Prod.ext ?_ rfl)
      simpa using Finset.mem_antidiagonal.1 hq
    show DQ.coeff i a (if j = 0 then b else 0) = 0
    rw [if_neg hj, DQ.coeff_zero_right]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (Nat.add_zero _)) h

/-- 1 is a left unit for series. -/
noncomputable def unitL (f : Nat -> R) : Path (DQ.starSeries (const 1) f) f :=
  Path.stepChain (funext fun n => by
    rw [DQ.starSeries_const, Finset.sum_eq_single (0, n)]
    · exact (DQ.zeroth _ _).toEq.trans (_root_.one_mul _)
    · rintro ⟨i, j⟩ hq hne
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        refine hne (Prod.ext rfl ?_)
        simpa using Finset.mem_antidiagonal.1 hq
      exact DQ.unit_left i _
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (Nat.zero_add _)) h)

/-- The first-order term of `a ⋆ b - b ⋆ a`. If `R` is commutative it is the Poisson bracket that the
deformation quantizes. -/
def poisson (a b : R) : R := DQ.coeff 1 a b - DQ.coeff 1 b a

/-- The commutator `a ⋆ b - b ⋆ a` as a series. -/
noncomputable def commutator (a b : R) : Nat -> R := fun n =>
  DQ.starSeries (const a) (const b) n - DQ.starSeries (const b) (const a) n

/-- The coefficient of `ħ` in the commutator. -/
noncomputable def firstOrder (a b : R) :
    Path (DQ.commutator a b 1) (DQ.poisson a b) :=
  Path.stepChain (by
    unfold commutator
    rw [starSeries_const_const, starSeries_const_const]
    rfl)

/-- The first-order part of associativity: `a B₁(b, c) - B₁(ab, c) + B₁(a, bc) - B₁(a, b) c = 0`. -/
theorem first_cocycle (a b c : R) :
    a * DQ.coeff 1 b c - DQ.coeff 1 (a * b) c + DQ.coeff 1 a (b * c) - DQ.coeff 1 a b * c = 0 := by
  have h := DQ.assoc 1 a b c
  have h0 : ∀ x y, DQ.coeff 0 x y = x * y := fun x y => (DQ.zeroth x y).toEq
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.map_singleton, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, Nat.succ_eq_add_one, Function.Embedding.refl_apply,
    Nat.zero_add, h0] at h
  have h' : a * DQ.coeff 1 b c + DQ.coeff 1 a (b * c) -
      (DQ.coeff 1 a b * c + DQ.coeff 1 (a * b) c) = 0 := sub_eq_zero.2 h.symm
  rw [← h']
  abel

/-- On a commutative algebra the bracket is a derivation in the first argument:
`{ab, c} = a {b, c} + {a, c} b`. -/
theorem poisson_leibniz (hA : ∀ x y : R, x * y = y * x) (a b c : R) :
    DQ.poisson (a * b) c = a * DQ.poisson b c + DQ.poisson a c * b := by
  have h1 := DQ.first_cocycle a b c
  have h2 := DQ.first_cocycle a c b
  have h3 := DQ.first_cocycle c a b
  rw [hA c b] at h2
  rw [hA c a, hA c (DQ.coeff 1 a b)] at h3
  unfold poisson
  rw [_root_.mul_sub, _root_.sub_mul]
  have h : (DQ.coeff 1 (a * b) c - DQ.coeff 1 c (a * b)) -
      (a * DQ.coeff 1 b c - a * DQ.coeff 1 c b + (DQ.coeff 1 a c * b - DQ.coeff 1 c a * b)) =
      -(a * DQ.coeff 1 b c - DQ.coeff 1 (a * b) c + DQ.coeff 1 a (b * c) - DQ.coeff 1 a b * c) +
      (a * DQ.coeff 1 c b - DQ.coeff 1 (a * c) b + DQ.coeff 1 a (b * c) - DQ.coeff 1 a c * b) -
      (DQ.coeff 1 a b * c - DQ.coeff 1 (a * c) b + DQ.coeff 1 c (a * b) - DQ.coeff 1 c a * b) := by
    abel
  rw [h1, h2, h3] at h
  exact sub_eq_zero.1 (h.trans (by abel))

/-- The bracket is a derivation in the second argument: `{a, bc} = b {a, c} + {a, b} c`. -/
theorem poisson_leibniz_right (hR : ∀ x y : R, x * y = y * x) (a b c : R) :
    DQ.poisson a (b * c) = b * DQ.poisson a c + DQ.poisson a b * c := by
  have h : ∀ x y, DQ.poisson x y = -DQ.poisson y x := fun x y => (neg_sub _ _).symm
  rw [h a, DQ.poisson_leibniz hR, h a c, h a b, mul_neg, neg_mul, neg_add]

theorem coeff_sub_left (n : Nat) (a b c : R) :
    DQ.coeff n (a - b) c = DQ.coeff n a c - DQ.coeff n b c := by
  have h := DQ.coeff_add_left n (a - b) b c
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem coeff_sub_right (n : Nat) (a b c : R) :
    DQ.coeff n a (b - c) = DQ.coeff n a b - DQ.coeff n a c := by
  have h := DQ.coeff_add_right n a (b - c) c
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The second-order part of associativity. -/
theorem second_order (a b c : R) :
    DQ.coeff 2 a b * c + DQ.coeff 1 (DQ.coeff 1 a b) c + DQ.coeff 2 (a * b) c -
      (a * DQ.coeff 2 b c + DQ.coeff 1 a (DQ.coeff 1 b c) + DQ.coeff 2 a (b * c)) = 0 := by
  have h := DQ.assoc 2 a b c
  have h0 : ∀ x y, DQ.coeff 0 x y = x * y := fun x y => (DQ.zeroth x y).toEq
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  simp only [h2, Finset.sum_insert (show ((0, 2) : Nat × Nat) ∉ ({(1, 1), (2, 0)} : Finset _) by decide),
    Finset.sum_insert (show ((1, 1) : Nat × Nat) ∉ ({(2, 0)} : Finset _) by decide),
    Finset.sum_singleton, h0] at h
  refine sub_eq_zero.2 ((Eq.trans ?_ h).trans ?_) <;> abel

/-- On a commutative algebra the bracket satisfies the Jacobi identity. So it is a Poisson bracket. -/
theorem poisson_jacobi (hR : ∀ x y : R, x * y = y * x) (a b c : R) :
    DQ.poisson a (DQ.poisson b c) + DQ.poisson b (DQ.poisson c a) +
      DQ.poisson c (DQ.poisson a b) = 0 := by
  have h1 := DQ.second_order a b c
  have h2 := DQ.second_order b c a
  have h3 := DQ.second_order c a b
  have h4 := DQ.second_order b a c
  have h5 := DQ.second_order a c b
  have h6 := DQ.second_order c b a
  rw [hR (DQ.coeff 2 a b) c] at h1
  rw [hR (DQ.coeff 2 b c) a, hR c a] at h2
  rw [hR (DQ.coeff 2 c a) b, hR c a] at h3
  rw [hR (DQ.coeff 2 b a) c, hR b a] at h4
  rw [hR (DQ.coeff 2 a c) b, hR c b] at h5
  rw [hR (DQ.coeff 2 c b) a, hR c b, hR b a] at h6
  simp only [poisson, coeff_sub_left, coeff_sub_right]
  linear_combination (norm := abel) h4 + h5 + h6 - h1 - h2 - h3

/-- The deformation without corrections. -/
noncomputable def constant (R : Type u) [Ring R] [Algebra ℂ R] : DeformationQuantData R where
  coeff := fun n a b => if n = 0 then a * b else 0
  coeff_add_left := fun n a b c => by
    split_ifs
    · exact _root_.add_mul a b c
    · exact (_root_.add_zero 0).symm
  coeff_add_right := fun n a b c => by
    split_ifs
    · exact _root_.mul_add a b c
    · exact (_root_.add_zero 0).symm
  coeff_smul_left := fun n t a b => by
    split_ifs
    · exact smul_mul_assoc t a b
    · exact (smul_zero t).symm
  coeff_smul_right := fun n t a b => by
    split_ifs
    · exact mul_smul_comm t a b
    · exact (smul_zero t).symm
  zeroth := fun _ _ => Path.refl _
  unit_left := fun _ _ => rfl
  unit_right := fun _ _ => rfl
  assoc := fun n a b c => Finset.sum_congr rfl fun p _ => by
    split_ifs <;> first
      | exact _root_.mul_assoc a b c
      | rw [zero_mul, mul_zero]
      | rfl

end DeformationQuantData

/-! ### A deformation with a bracket that isn't zero -/

/-- The commutative algebra `ℂ ⊕ ℂ³` in which products of elements of `ℂ³` are zero. -/
abbrev HeisenbergAlg : Type := TrivSqZeroExt ℂ (ℂ × ℂ × ℂ)

/-- `B₁` for the basis `x, y, z` of `ℂ³`: `B₁(x, y) = z`, and zero on the other pairs. -/
def heisenbergTerm (a b : HeisenbergAlg) : HeisenbergAlg :=
  TrivSqZeroExt.inr (0, 0, a.snd.1 * b.snd.2.1)

/-- The star product `a ⋆ b = ab + ħ B₁(a, b)`. -/
noncomputable def heisenbergDeformation : DeformationQuantData HeisenbergAlg where
  coeff := fun n => match n with
    | 0 => fun a b => a * b
    | 1 => heisenbergTerm
    | _ + 2 => fun _ _ => 0
  coeff_add_left := fun n a b c => match n with
    | 0 => _root_.add_mul a b c
    | 1 => by ext <;> simp [heisenbergTerm, _root_.add_mul]
    | _ + 2 => (_root_.add_zero 0).symm
  coeff_add_right := fun n a b c => match n with
    | 0 => _root_.mul_add a b c
    | 1 => by ext <;> simp [heisenbergTerm, _root_.mul_add]
    | _ + 2 => (_root_.add_zero 0).symm
  coeff_smul_left := fun n t a b => match n with
    | 0 => smul_mul_assoc t a b
    | 1 => by ext <;> simp [heisenbergTerm, _root_.mul_assoc]
    | _ + 2 => (smul_zero t).symm
  coeff_smul_right := fun n t a b => match n with
    | 0 => mul_smul_comm t a b
    | 1 => by ext <;> simp [heisenbergTerm, mul_left_comm]
    | _ + 2 => (smul_zero t).symm
  zeroth := fun _ _ => Path.refl _
  unit_left := fun n a => match n with
    | 0 => by ext <;> simp [heisenbergTerm]
    | _ + 1 => rfl
  unit_right := fun n a => match n with
    | 0 => by ext <;> simp [heisenbergTerm]
    | _ + 1 => rfl
  assoc := fun n a b c => by
    match n with
    | 0 =>
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton]
      exact _root_.mul_assoc a b c
    | 1 =>
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      show heisenbergTerm a b * c + heisenbergTerm (a * b) c =
        a * heisenbergTerm b c + heisenbergTerm a (b * c)
      ext <;> simp [heisenbergTerm]
      ring
    | n + 2 =>
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · rintro ⟨p, q⟩ hpq
        have h := Finset.mem_antidiagonal.1 hpq
        match p, q, h with
        | 0, _ + 2, _ => exact mul_zero a
        | 1, _ + 2, _ => ext <;> simp [heisenbergTerm]
        | 1, 1, _ => ext <;> simp [heisenbergTerm]
        | _ + 2, _, _ => rfl
      · rintro ⟨p, q⟩ hpq
        have h := Finset.mem_antidiagonal.1 hpq
        match p, q, h with
        | 0, _ + 2, _ => exact zero_mul c
        | 1, _ + 2, _ => ext <;> simp [heisenbergTerm]
        | 1, 1, _ => ext <;> simp [heisenbergTerm]
        | _ + 2, _, _ => rfl

/-- Its bracket is `{x, y} = z`, which isn't zero. -/
theorem heisenberg_poisson :
    heisenbergDeformation.poisson (TrivSqZeroExt.inr (1, 0, 0)) (TrivSqZeroExt.inr (0, 1, 0)) =
        TrivSqZeroExt.inr (0, 0, 1) ∧
      (TrivSqZeroExt.inr (0, 0, 1) : HeisenbergAlg) ≠ 0 := by
  constructor
  · show heisenbergTerm _ _ - heisenbergTerm _ _ = _
    ext <;> simp [heisenbergTerm]
  · intro h
    have h1 := _root_.congrArg (fun a : HeisenbergAlg => a.snd.2.2) h
    exact one_ne_zero h1

variable (R : Type u) [Ring R] [Algebra ℂ R] (DQ : DeformationQuantData R)

-- ============================================================================
-- Theorem 74: Zeroth-order deformation recovers multiplication
-- ============================================================================
noncomputable def deformation_zeroth (a b : R) :
    Path (DQ.starProd a b 0) (a * b) :=
  DQ.zeroth a b

-- ============================================================================
-- Theorem 75: Left unit chain for star product
-- ============================================================================
noncomputable def deformation_unit_chain (f : Nat -> R) :
    Path (DQ.starSeries (DeformationQuantData.const (1 : R))
      (DQ.starSeries (DeformationQuantData.const (1 : R)) f)) f :=
  Path.trans
    (DQ.unitL (DQ.starSeries (DeformationQuantData.const (1 : R)) f))
    (DQ.unitL f)

-- ============================================================================
-- Theorem 76: the first-order term of the commutator is the bracket
-- ============================================================================
noncomputable def deformation_first_order (a b : R) :
    Path (DQ.commutator a b 1) (DQ.poisson a b) :=
  DQ.firstOrder a b

-- ============================================================================
-- Theorem 77: the bracket is skew
-- ============================================================================
noncomputable def deformation_first_symm (a b : R) :
    Path (DQ.poisson a b) (-DQ.poisson b a) :=
  Path.stepChain (neg_sub _ _).symm

-- ============================================================================
-- Theorem 78: First-order chain to the bracket with the arguments exchanged
-- ============================================================================
noncomputable def deformation_first_chain (a b : R) :
    Path (DQ.commutator a b 1) (-DQ.poisson b a) :=
  Path.trans
    (DQ.firstOrder a b)
    (deformation_first_symm R DQ a b)

end RealStructuresQuantization
end Algebra
end Path
end ComputationalPaths

namespace ComputationalPaths.Path.Algebra.NoncommutativeGeometry

universe u

/-! ## Representative extended noncommutative-geometry paths -/

@[inline] noncomputable def gelfand_rep_triple
    (A : ComputationalPaths.Path.Algebra.RealStructuresQuantization.CStarAlg)
    (GN : ComputationalPaths.Path.Algebra.RealStructuresQuantization.GelfandNaimarkRep A)
    (a b c : A.Carrier) (h : GN.Hilb) :=
  ComputationalPaths.Path.Algebra.RealStructuresQuantization.gelfand_rep_triple A GN a b c h

theorem gelfand_rep_triple_length
    (A : ComputationalPaths.Path.Algebra.RealStructuresQuantization.CStarAlg)
    (GN : ComputationalPaths.Path.Algebra.RealStructuresQuantization.GelfandNaimarkRep A)
    (a b c : A.Carrier) (h : GN.Hilb) :
    _root_.ComputationalPaths.Path.length (gelfand_rep_triple A GN a b c h) =
      _root_.ComputationalPaths.Path.length (GN.rep_mul (A.mul a b) c h) +
      _root_.ComputationalPaths.Path.length (GN.rep_mul a b (GN.rep c h)) := by
  simp [gelfand_rep_triple,
    ComputationalPaths.Path.Algebra.RealStructuresQuantization.gelfand_rep_triple]

@[inline] noncomputable def gelfand_rep_one_one
    (A : ComputationalPaths.Path.Algebra.RealStructuresQuantization.CStarAlg)
    (GN : ComputationalPaths.Path.Algebra.RealStructuresQuantization.GelfandNaimarkRep A)
    (h : GN.Hilb) :=
  ComputationalPaths.Path.Algebra.RealStructuresQuantization.gelfand_rep_one_one A GN h

theorem gelfand_rep_one_one_length
    (A : ComputationalPaths.Path.Algebra.RealStructuresQuantization.CStarAlg)
    (GN : ComputationalPaths.Path.Algebra.RealStructuresQuantization.GelfandNaimarkRep A)
    (h : GN.Hilb) :
    _root_.ComputationalPaths.Path.length (gelfand_rep_one_one A GN h) =
      _root_.ComputationalPaths.Path.length (GN.rep_mul A.one A.one h) +
      (_root_.ComputationalPaths.Path.length (GN.rep_one h) +
       _root_.ComputationalPaths.Path.length (GN.rep_one h)) := by
  simp [gelfand_rep_one_one,
    ComputationalPaths.Path.Algebra.RealStructuresQuantization.gelfand_rep_one_one]

@[inline] noncomputable def real_sym_gam_roundtrip
    (RG : ComputationalPaths.Path.Algebra.RealStructuresQuantization.RealGradedData)
    (h : RG.triple.HSpace) :=
  ComputationalPaths.Path.Algebra.RealStructuresQuantization.real_sym_gam_roundtrip RG h

theorem real_sym_gam_roundtrip_length
    (RG : ComputationalPaths.Path.Algebra.RealStructuresQuantization.RealGradedData)
    (h : RG.triple.HSpace) :
    _root_.ComputationalPaths.Path.length (real_sym_gam_roundtrip RG h) =
      _root_.ComputationalPaths.Path.length (RG.SymGam h) +
      _root_.ComputationalPaths.Path.length (RG.SymGam h) := by
  simp [real_sym_gam_roundtrip,
    ComputationalPaths.Path.Algebra.RealStructuresQuantization.real_sym_gam_roundtrip]

@[inline] noncomputable def deformation_unit_chain
    (A : Type u) [Ring A] [Algebra ℂ A]
    (DQ : ComputationalPaths.Path.Algebra.RealStructuresQuantization.DeformationQuantData A)
    (f : Nat → A) :=
  ComputationalPaths.Path.Algebra.RealStructuresQuantization.deformation_unit_chain A DQ f

theorem deformation_unit_chain_length
    (A : Type u) [Ring A] [Algebra ℂ A]
    (DQ : ComputationalPaths.Path.Algebra.RealStructuresQuantization.DeformationQuantData A)
    (f : Nat → A) :
    _root_.ComputationalPaths.Path.length (deformation_unit_chain A DQ f) =
      _root_.ComputationalPaths.Path.length
        (DQ.unitL (DQ.starSeries
          (ComputationalPaths.Path.Algebra.RealStructuresQuantization.DeformationQuantData.const
            (1 : A)) f)) +
      _root_.ComputationalPaths.Path.length (DQ.unitL f) := by
  simp [deformation_unit_chain,
    ComputationalPaths.Path.Algebra.RealStructuresQuantization.deformation_unit_chain]

@[inline] noncomputable def deformation_first_chain
    (A : Type u) [Ring A] [Algebra ℂ A]
    (DQ : ComputationalPaths.Path.Algebra.RealStructuresQuantization.DeformationQuantData A)
    (a b : A) :=
  ComputationalPaths.Path.Algebra.RealStructuresQuantization.deformation_first_chain A DQ a b

theorem deformation_first_chain_length
    (A : Type u) [Ring A] [Algebra ℂ A]
    (DQ : ComputationalPaths.Path.Algebra.RealStructuresQuantization.DeformationQuantData A)
    (a b : A) :
    _root_.ComputationalPaths.Path.length (deformation_first_chain A DQ a b) =
      _root_.ComputationalPaths.Path.length (DQ.firstOrder a b) +
      _root_.ComputationalPaths.Path.length
        (ComputationalPaths.Path.Algebra.RealStructuresQuantization.deformation_first_symm
          A DQ a b) := by
  simp [deformation_first_chain,
    ComputationalPaths.Path.Algebra.RealStructuresQuantization.deformation_first_chain,
    ComputationalPaths.Path.Algebra.RealStructuresQuantization.deformation_first_symm]

end ComputationalPaths.Path.Algebra.NoncommutativeGeometry
