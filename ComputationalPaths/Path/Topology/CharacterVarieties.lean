/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Character Varieties

This module formalizes character varieties, the Goldman symplectic form,
the Hitchin system, non-abelian Hodge correspondence, opers, WKB approximation,
and spectral curves using the computational paths framework.

## Mathematical Background

- **Character varieties**: Hom(π₁(Σ), G)/G parametrize flat G-bundles on a surface Σ
- **Goldman symplectic form**: natural symplectic structure on the smooth locus
- **Hitchin system**: completely integrable system on moduli of Higgs bundles
- **Non-abelian Hodge**: M_flat ≅ M_Higgs ≅ M_dR as complex analytic spaces
- **Opers**: special flat connections with maximal flag reduction
- **WKB approximation**: asymptotic analysis of flat connections as ℏ → 0
- **Spectral curves**: Σ̃ → Σ encoding eigenvalues of the Higgs field

## Main results

- `Representation.torus_commutes`: a representation of the torus group is a pair of
  commuting elements
- `doubleRep`: every pair of elements gives a representation of the genus 2 group
- `symmetricRep_irreducible`: one of them, in the symmetric group on three letters,
  is irreducible
- `torusBracket`: the Goldman bracket of the torus satisfies the Jacobi identity
- `goldman_no_two_torsion`: a group with a symplectic form has no element of order 2
- `hitchinBaseDim_eq`: in genus `g ≥ 2` the dimension of the Hitchin base is
  `n² (g - 1) + 1`
- `hitchinBaseDim_zero`, `hitchinBaseDim_one`: it is 0 in genus 0 and `n` in genus 1
- `spectralGenus_eq_baseDim`: in genus `g ≥ 2` it is also the genus of the spectral curve

The moduli spaces are only recorded by their dimensions.  Opers and WKB data are only recorded
by numbers: there is no flag, no transversality and no expansion in `ℏ`.  The dimensions of
representation and character varieties are those of the irreducible locus, for genus at least 2 and a
structure group with finite centre.

## References

- Goldman, "The symplectic nature of fundamental groups of surfaces"
- Hitchin, "The self-duality equations on a Riemann surface"
- Simpson, "Higgs bundles and local systems"
- Fock-Goncharov, "Moduli spaces of local systems and higher Teichmüller theory"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace CharacterVarieties

universe u

/-! ## Surface Groups and Representations -/

/-- The fundamental group of a closed surface, by its standard presentation. -/
structure SurfaceGroup where
  /-- Genus. -/
  genus : Nat
  /-- Number of generators. -/
  numGenerators : Nat
  /-- There are two generators for each handle. -/
  gen_eq : Path numGenerators (2 * genus)
  /-- Euler characteristic. -/
  eulerChar : Int
  /-- It is `2 - 2g`. -/
  euler_eq : Path eulerChar (2 - 2 * (genus : Int))

/-- The surface group of genus `g`. -/
noncomputable def surfaceGroup (g : Nat) : SurfaceGroup where
  genus := g
  numGenerators := 2 * g
  gen_eq := Path.refl _
  eulerChar := 2 - 2 * (g : Int)
  euler_eq := Path.refl _

/-- The structure group, with its numerical invariants. -/
structure LieGroupData where
  /-- Underlying type. -/
  carrier : Type u
  /-- The group structure. -/
  group : Group carrier
  /-- Dimension. -/
  dim : Nat
  /-- Rank. -/
  rank : Nat
  /-- Whether the group is compact. -/
  isCompact : Bool

instance (G : LieGroupData.{u}) : Group G.carrier := G.group

/-- The centre is finite.  Among connected reductive groups these are the semisimple
ones. -/
def LieGroupData.FiniteCenter (G : LieGroupData.{u}) : Prop :=
  {z : G.carrier | ∀ h : G.carrier, z * h = h * z}.Finite

/-- The product of the commutators `[aᵢ, bᵢ]` of a list of pairs. -/
def relator {C : Type u} [Group C] (l : List (C × C)) : C :=
  (l.map (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)).prod

/-- A representation of the surface group: images of the generators that satisfy the
relation `[a₁, b₁] ⋯ [a_g, b_g] = 1`. -/
structure Representation (sg : SurfaceGroup) (G : LieGroupData.{u}) where
  /-- The images of the generators `aᵢ, bᵢ`. -/
  images : List (G.carrier × G.carrier)
  /-- There is a pair for each handle. -/
  length_eq : Path images.length sg.genus
  /-- The relation of the surface group holds. -/
  relation_satisfied : Path (relator images) 1

/-- A representation is irreducible if only central elements commute with its
image. -/
def Representation.Irreducible {sg : SurfaceGroup} {G : LieGroupData.{u}}
    (ρ : Representation sg G) : Prop :=
  ∀ g : G.carrier, (∀ p ∈ ρ.images, g * p.1 = p.1 * g ∧ g * p.2 = p.2 * g) →
    ∀ h : G.carrier, g * h = h * g

/-- An irreducible representation. -/
structure IrreducibleRep (sg : SurfaceGroup) (G : LieGroupData.{u}) extends
    Representation sg G where
  /-- Only central elements stabilize it. -/
  irreducible : toRepresentation.Irreducible

/-- The conjugate of a representation. -/
noncomputable def Representation.conj {sg : SurfaceGroup} {G : LieGroupData.{u}}
    (ρ : Representation sg G) (g : G.carrier) : Representation sg G where
  images := ρ.images.map (fun p => (g * p.1 * g⁻¹, g * p.2 * g⁻¹))
  length_eq := Path.trans (Path.stepChain (List.length_map _)) ρ.length_eq
  relation_satisfied := Path.stepChain (by
    have key : ∀ l : List (G.carrier × G.carrier),
        relator (l.map (fun p => (g * p.1 * g⁻¹, g * p.2 * g⁻¹))) =
          g * relator l * g⁻¹ := by
      intro l
      induction l with
      | nil => simp [relator]
      | cons a l ih =>
          simp only [relator, List.map_cons, List.prod_cons] at *
          rw [ih]
          group
    rw [key, ρ.relation_satisfied.toEq]
    group)

/-- The two images of a representation of the torus group commute. -/
theorem Representation.torus_commutes {G : LieGroupData.{u}} {a b : G.carrier}
    (ρ : Representation (surfaceGroup 1) G) (h : ρ.images = [(a, b)]) : a * b = b * a := by
  have hr := ρ.relation_satisfied.toEq
  rw [h] at hr
  simp only [relator, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] at hr
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hr

/-- Any two elements give a representation of the genus 2 group, because
`[a, b] [b, a] = 1`. -/
noncomputable def doubleRep (G : LieGroupData.{u}) (a b : G.carrier) :
    Representation (surfaceGroup 2) G where
  images := [(a, b), (b, a)]
  length_eq := Path.refl _
  relation_satisfied := Path.stepChain (by
    simp only [relator, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    group)

/-- The symmetric group on three letters. -/
def symmetricThree : LieGroupData.{0} where
  carrier := Equiv.Perm (Fin 3)
  group := inferInstance
  dim := 0
  rank := 0
  isCompact := true

/-- Two transpositions that generate it. -/
def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The second transposition. -/
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- They don't commute, so they don't give a representation of the torus group. -/
theorem no_torus_rep_of_swaps :
    ¬ ∃ ρ : Representation (surfaceGroup 1) symmetricThree,
        ρ.images = [((swap01 : Equiv.Perm (Fin 3)), (swap12 : Equiv.Perm (Fin 3)))] := by
  rintro ⟨ρ, h⟩
  have hc : swap01 * swap12 = swap12 * swap01 := ρ.torus_commutes h
  have h0 : (swap01 * swap12) 0 = (swap12 * swap01) 0 := by rw [hc]
  revert h0
  decide

/-- In genus 2 they give an irreducible representation. -/
theorem symmetricRep_irreducible :
    (doubleRep symmetricThree swap01 swap12).Irreducible := by
  intro g hg
  have h := hg (swap01, swap12) (by exact List.mem_cons_self ..)
  have key : ∀ g : Equiv.Perm (Fin 3),
      (∀ i, (g * swap01) i = (swap01 * g) i) → (∀ i, (g * swap12) i = (swap12 * g) i) →
        ∀ i, g i = i := by
    decide
  have h1 : g = (1 : Equiv.Perm (Fin 3)) := Equiv.ext
    (key g (fun i => by
        have := h.1
        exact _root_.congrArg (fun p : Equiv.Perm (Fin 3) => p i) this)
      (fun i => by
        have := h.2
        exact _root_.congrArg (fun p : Equiv.Perm (Fin 3) => p i) this))
  intro k
  rw [h1]
  exact (one_mul (M := Equiv.Perm (Fin 3)) k).trans (mul_one (M := Equiv.Perm (Fin 3)) k).symm

/-- The trivial representation there is reducible. -/
theorem trivialRep_not_irreducible :
    ¬ (doubleRep symmetricThree (1 : Equiv.Perm (Fin 3))
        (1 : Equiv.Perm (Fin 3))).Irreducible := by
  intro h
  have hc : swap01 * swap12 = swap12 * swap01 := h swap01 (by
    intro p hp
    have hp' : p = ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) := by
      rcases List.mem_cons.1 hp with h | h
      · exact h
      · exact List.mem_singleton.1 h
    rw [hp']
    exact ⟨((mul_one (M := Equiv.Perm (Fin 3)) _).trans
        (one_mul (M := Equiv.Perm (Fin 3)) _).symm),
      ((mul_one (M := Equiv.Perm (Fin 3)) _).trans
        (one_mul (M := Equiv.Perm (Fin 3)) _).symm)⟩) swap12
  have h0 : (swap01 * swap12) 0 = (swap12 * swap01) 0 := by rw [hc]
  revert h0
  decide

/-- The irreducible locus of the representation variety, for a reductive group with finite
centre and genus at least 2: `2g` elements with one relation.  In genus 0 and 1 the
relation is not transverse and the formula fails. -/
structure RepresentationVariety (sg : SurfaceGroup) (G : LieGroupData.{u}) where
  /-- The genus is at least 2. -/
  genus_ge : 2 ≤ sg.genus
  /-- The structure group has finite centre. -/
  finite_center : G.FiniteCenter
  /-- Dimension of the irreducible locus. -/
  dimension : Int
  /-- It is `(2g - 1) dim G`. -/
  expected_dim : Path dimension ((2 * (sg.genus : Int) - 1) * (G.dim : Int))
  /-- Number of components. -/
  numComponents : Nat

/-! ## Character Variety -/

/-- The irreducible locus of the character variety, for a reductive group with finite
centre and genus at least 2: representations up to conjugation.  In genus 1 the formula
fails: for `SL₂` the dimension is 2, not 0. -/
structure CharacterVariety (sg : SurfaceGroup) (G : LieGroupData.{u}) where
  /-- The genus is at least 2. -/
  genus_ge : 2 ≤ sg.genus
  /-- The structure group has finite centre. -/
  finite_center : G.FiniteCenter
  /-- Dimension of the irreducible locus. -/
  dimension : Int
  /-- It is `(2g - 2) dim G`. -/
  expected_dim : Path dimension ((2 * (sg.genus : Int) - 2) * (G.dim : Int))
  /-- Whether there are singularities. -/
  hasSingularities : Bool

/-- Conjugation takes away `dim G` dimensions. -/
theorem charvar_dimension {sg : SurfaceGroup} {G : LieGroupData.{u}}
    (R : RepresentationVariety sg G) (X : CharacterVariety sg G) :
    R.dimension - X.dimension = (G.dim : Int) := by
  rw [R.expected_dim.toEq, X.expected_dim.toEq]
  ring

/-- The dimension is `-χ` times the dimension of the group. -/
noncomputable def charvar_dimension_euler {sg : SurfaceGroup} {G : LieGroupData.{u}}
    (X : CharacterVariety sg G) : Path X.dimension (-sg.eulerChar * (G.dim : Int)) :=
  Path.trans X.expected_dim (Path.stepChain (by
    rw [sg.euler_eq.toEq]
    ring))

/-- The dimension is at least twice the dimension of the group. -/
theorem CharacterVariety.two_mul_dim_le {sg : SurfaceGroup} {G : LieGroupData.{u}}
    (X : CharacterVariety sg G) : 2 * (G.dim : Int) ≤ X.dimension := by
  rw [X.expected_dim.toEq]
  have h : (2 : Int) ≤ sg.genus := by exact_mod_cast X.genus_ge
  exact mul_le_mul_of_nonneg_right (by linarith) (Int.natCast_nonneg _)

/-- The character variety of the symmetric group on three letters in genus 2 is a finite
set of points. -/
noncomputable def symmetricCharacterVariety :
    CharacterVariety (surfaceGroup 2) symmetricThree where
  genus_ge := le_refl 2
  finite_center := @Set.toFinite (Equiv.Perm (Fin 3)) _ _
  dimension := 0
  expected_dim := Path.stepChain rfl
  hasSingularities := false

/-! ## Goldman bracket and symplectic form -/

/-- A bracket of the form `{a, b} = i(a, b) (a + b)` on classes that can be added, where `i` is
the intersection number.  The Goldman bracket of the torus has this form.  On a surface of higher
genus the Goldman bracket is a signed sum over the intersection points, whose terms can be
different free homotopy classes.  That is not covered. -/
structure GoldmanBracket where
  /-- The classes. -/
  classes : Type u
  /-- Addition of classes. -/
  add : classes → classes → classes
  /-- It is commutative, so `{a, b}` and `{b, a}` are multiples of the same class. -/
  add_comm : ∀ a b, Path (add a b) (add b a)
  /-- It is associative, so the terms of the Jacobi identity are multiples of one class. -/
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  /-- The intersection number. -/
  index : classes → classes → Int
  /-- The bracket is skew-symmetric. -/
  skew : ∀ a b, Path (index a b) (-(index b a))
  /-- The coefficient of `a + b + c` in the Jacobi identity. -/
  jacobi : ∀ a b c, Path (index b c * index a (add b c) + index c a * index b (add c a) +
    index a b * index c (add a b)) 0

/-- The intersection number of classes on the torus. -/
def det2 (a b : Int × Int) : Int :=
  a.1 * b.2 - a.2 * b.1

/-- The Goldman bracket of the torus. -/
noncomputable def torusBracket : GoldmanBracket.{0} where
  classes := Int × Int
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  add_comm := fun a b => Path.stepChain (by ext <;> exact _root_.add_comm _ _)
  add_assoc := fun a b c => Path.stepChain (by ext <;> exact _root_.add_assoc _ _ _)
  index := det2
  skew := fun a b => Path.stepChain (by unfold det2; ring)
  jacobi := fun a b c => Path.stepChain (by unfold det2; ring)

/-- The meridian and the longitude meet once. -/
theorem torus_index_one : det2 (1, 0) (0, 1) = 1 := by decide

/-- The dot product is not skew-symmetric, so it is not the index of a Goldman bracket. -/
theorem dot_not_goldman (B : GoldmanBracket.{0}) (e : B.classes ≃ Int × Int)
    (h : ∀ a b, B.index a b = (e a).1 * (e b).1 + (e a).2 * (e b).2) : False := by
  have hs := (B.skew (e.symm (1, 0)) (e.symm (1, 0))).toEq
  rw [h, Equiv.apply_symm_apply] at hs
  revert hs
  decide

/-- A symplectic form with integral values on an abelian group: a form that is additive in both
arguments, skew-symmetric and nondegenerate.  Goldman's form has real or complex values and lives
on the tangent spaces of a character variety; here the group is arbitrary. -/
structure GoldmanSymplecticForm where
  /-- The tangent vectors. -/
  tangent : Type u
  /-- They form an abelian group. -/
  [group : AddCommGroup tangent]
  /-- The form. -/
  pairing : tangent → tangent → Int
  /-- It is additive in the first argument. -/
  pairing_add : ∀ a b c, Path (pairing (a + b) c) (pairing a c + pairing b c)
  /-- It is skew-symmetric. -/
  skewSymmetric : ∀ a b, Path (pairing a b) (-(pairing b a))
  /-- It is nondegenerate. -/
  nonDegenerate : ∀ a, (∀ b, pairing a b = 0) → a = 0

instance (ω : GoldmanSymplecticForm.{u}) : AddCommGroup ω.tangent := ω.group

/-- The intersection form on the classes of the torus is symplectic. -/
noncomputable def torusSymplecticForm : GoldmanSymplecticForm.{0} where
  tangent := Int × Int
  pairing := det2
  pairing_add := fun a b c => Path.stepChain (by
    show (a.1 + b.1) * c.2 - (a.2 + b.2) * c.1 = _
    unfold det2
    ring)
  skewSymmetric := fun a b => Path.stepChain (by unfold det2; ring)
  nonDegenerate := fun a h => by
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    simp only [det2] at h1 h2
    exact Prod.ext (by show a.1 = 0; omega) (by show a.2 = 0; omega)

/-- A vector pairs to zero with itself. -/
theorem goldman_self (ω : GoldmanSymplecticForm.{u}) (a : ω.tangent) :
    ω.pairing a a = 0 := by
  have h := (ω.skewSymmetric a a).toEq
  omega

/-- The form is additive in the second argument too. -/
noncomputable def goldman_add_right (ω : GoldmanSymplecticForm.{u}) (a b c : ω.tangent) :
    Path (ω.pairing a (b + c)) (ω.pairing a b + ω.pairing a c) :=
  Path.stepChain (by
    rw [(ω.skewSymmetric a (b + c)).toEq, (ω.pairing_add b c a).toEq,
      (ω.skewSymmetric a b).toEq, (ω.skewSymmetric a c).toEq]
    ring)

/-- A group with a symplectic form has no element of order 2, because the form is additive and
nondegenerate. -/
theorem goldman_no_two_torsion (ω : GoldmanSymplecticForm.{u}) (a : ω.tangent)
    (h : a + a = 0) : a = 0 := by
  refine ω.nonDegenerate a (fun b => ?_)
  have h0 := (ω.pairing_add 0 0 b).toEq
  have h1 := (ω.pairing_add a a b).toEq
  rw [add_zero] at h0
  rw [h] at h1
  omega

/-! ## Higgs Bundles and Hitchin System -/

/-- A Higgs bundle, by its numerical invariants. -/
structure HiggsBundle where
  /-- Rank. -/
  rank : Nat
  /-- Degree. -/
  degree : Int
  /-- Whether the bundle is stable. -/
  stable : Bool

/-- The number of sections of the `i`-th power of the canonical bundle of a curve of
genus `g`.  The power 0 is trivial.  For `i ≥ 2` the power has negative degree in genus 0,
is trivial in genus 1, and in higher genus Riemann-Roch gives the number. -/
def canonicalSections (g : Int) (i : Nat) : Int :=
  if i = 0 then 1
  else if i = 1 then g
  else if g = 0 then 0
  else if g = 1 then 1
  else (2 * (i : Int) - 1) * (g - 1)

/-- The trivial bundle has one section. -/
theorem canonicalSections_zero (g : Int) : canonicalSections g 0 = 1 :=
  if_pos rfl

/-- On an elliptic curve every power is trivial, so it has one section. -/
theorem canonicalSections_genus_one (i : Nat) : canonicalSections 1 i = 1 := by
  unfold canonicalSections
  split_ifs <;> first | rfl | omega

/-- The dimension of the Hitchin base for rank `n`: the coefficients of the
characteristic polynomial are sections of the powers `1, …, n`. -/
def hitchinBaseDim (g : Int) : Nat → Int
  | 0 => 0
  | n + 1 => hitchinBaseDim g n + canonicalSections g (n + 1)

/-- In genus 0 the base is a point. -/
theorem hitchinBaseDim_zero (n : Nat) : hitchinBaseDim 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [hitchinBaseDim, ih, zero_add]
      have h0 : ¬ n + 1 = 0 := by omega
      simp only [canonicalSections, h0, if_false, if_true]
      split_ifs <;> rfl

/-- In genus 1 its dimension is the rank. -/
theorem hitchinBaseDim_one (n : Nat) : hitchinBaseDim 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [hitchinBaseDim, ih, canonicalSections_genus_one]
      push_cast
      rfl

/-- In genus `g ≥ 2` its dimension is `n² (g - 1) + 1`. -/
theorem hitchinBaseDim_eq (g : Int) (hg : 2 ≤ g) (n : Nat) :
    hitchinBaseDim g (n + 1) = ((n : Int) + 1) ^ 2 * (g - 1) + 1 := by
  induction n with
  | zero =>
      simp only [hitchinBaseDim, canonicalSections]
      norm_num
  | succ n ih =>
      rw [hitchinBaseDim, ih]
      have h0 : ¬ n + 1 + 1 = 0 := by omega
      have h1 : ¬ n + 1 + 1 = 1 := by omega
      have h2 : ¬ g = 0 := by omega
      have h3 : ¬ g = 1 := by omega
      simp only [canonicalSections, h0, h1, h2, h3, if_false]
      push_cast
      ring

/-- The Hitchin map from the moduli space of Higgs bundles of degree 0. -/
structure HitchinMap (sg : SurfaceGroup) where
  /-- Rank of the bundles. -/
  rank : Nat
  /-- Dimension of the base. -/
  baseDim : Int
  /-- The base is the space of characteristic polynomials. -/
  base_eq : Path baseDim (hitchinBaseDim sg.genus rank)
  /-- Dimension of the generic fibre. -/
  fiberDim : Int
  /-- The generic fibre is Lagrangian: it has half the dimension. -/
  generic_fiber_abelian : Path fiberDim baseDim

/-- The dimension of the moduli space, for rank `n ≥ 1` and genus at least 2. -/
theorem hitchin_moduli_dim {sg : SurfaceGroup} (hm : HitchinMap sg) (hg : 2 ≤ sg.genus)
    (n : Nat) (h : hm.rank = n + 1) :
    hm.baseDim + hm.fiberDim = 2 * ((n : Int) + 1) ^ 2 * ((sg.genus : Int) - 1) + 2 := by
  rw [hm.generic_fiber_abelian.toEq, hm.base_eq.toEq, h,
    hitchinBaseDim_eq _ (by exact_mod_cast hg)]
  ring

/-- Over an elliptic curve the moduli space has twice the rank as dimension. -/
theorem hitchin_moduli_dim_genus_one (hm : HitchinMap (surfaceGroup 1)) :
    hm.baseDim + hm.fiberDim = 2 * (hm.rank : Int) := by
  have h : hm.baseDim = hitchinBaseDim 1 hm.rank := hm.base_eq.toEq
  rw [hm.generic_fiber_abelian.toEq, h, hitchinBaseDim_one]
  ring

/-- A section of the Hitchin map. -/
structure HitchinSection (sg : SurfaceGroup) where
  /-- The Hitchin map. -/
  hitchinMap : HitchinMap sg
  /-- Dimension of the section. -/
  sectionDim : Int
  /-- It is the dimension of the base. -/
  section_exists : Path sectionDim hitchinMap.baseDim

/-- The section and the generic fibre have complementary dimensions, and both have half
the dimension of the moduli space. -/
noncomputable def hitchin_section_lagrangian {sg : SurfaceGroup} (hs : HitchinSection sg) :
    Path (2 * hs.sectionDim) (hs.hitchinMap.baseDim + hs.hitchinMap.fiberDim) :=
  Path.stepChain (by
    rw [hs.section_exists.toEq, hs.hitchinMap.generic_fiber_abelian.toEq]
    ring)

/-! ## Non-Abelian Hodge Correspondence -/

/-- A flat connection, with its holonomy. -/
structure FlatConnection (sg : SurfaceGroup) (G : LieGroupData.{u}) where
  /-- The holonomy representation. -/
  rep : Representation sg G
  /-- Curvature. -/
  curvature : Int
  /-- The curvature vanishes. -/
  flat : Path curvature 0

/-- The non-abelian Hodge correspondence, by dimensions: the moduli space of Higgs
bundles is diffeomorphic to the de Rham moduli space. -/
structure NonAbelianHodge (sg : SurfaceGroup) where
  /-- The Hitchin map on the Higgs side. -/
  hitchinMap : HitchinMap sg
  /-- Dimension of the de Rham moduli space. -/
  deRhamDim : Int
  /-- The dimensions agree. -/
  diffeomorphism : Path deRhamDim (hitchinMap.baseDim + hitchinMap.fiberDim)

/-- The dimension of the de Rham moduli space is even. -/
theorem nah_even {sg : SurfaceGroup} (nah : NonAbelianHodge sg) :
    nah.deRhamDim = 2 * nah.hitchinMap.baseDim := by
  rw [nah.diffeomorphism.toEq, nah.hitchinMap.generic_fiber_abelian.toEq]
  ring

/-! ## Opers -/

/-- Numerical data of an oper: a flat connection and the length of a flag, which is the rank of
the group.  An oper has a reduction to a Borel subgroup that is transversal to the connection.
Neither the reduction nor the transversality is recorded. -/
structure Oper (sg : SurfaceGroup) (G : LieGroupData.{u}) where
  /-- The flat connection. -/
  flatConn : FlatConnection sg G
  /-- Length of the flag. -/
  flagDim : Nat
  /-- It is the rank, as for a complete flag. -/
  transversal : Path flagDim G.rank

/-- The space of opers is an affine space over the Hitchin base. -/
structure OperSpace (sg : SurfaceGroup) where
  /-- The Hitchin section it corresponds to. -/
  hitchinSec : HitchinSection sg
  /-- Dimension of the space of opers. -/
  dimension : Int
  /-- It is the dimension of the Hitchin base. -/
  affine : Path dimension hitchinSec.hitchinMap.baseDim

/-- Opers and the Hitchin section have the same dimension. -/
noncomputable def oper_hitchin_corr {sg : SurfaceGroup} (os : OperSpace sg) :
    Path os.dimension os.hitchinSec.sectionDim :=
  Path.trans os.affine (Path.symm os.hitchinSec.section_exists)

/-! ## Spectral Curves and WKB -/

/-- The spectral curve of a Higgs bundle, a branched cover of the surface. -/
structure SpectralCurve (sg : SurfaceGroup) where
  /-- Genus of the spectral curve. -/
  spectralGenus : Nat
  /-- Degree of the covering. -/
  coveringDegree : Nat
  /-- Number of simple branch points. -/
  ramificationPoints : Nat
  /-- The Riemann-Hurwitz formula. -/
  riemann_hurwitz : Path (2 * (spectralGenus : Int) - 2)
    ((coveringDegree : Int) * (2 * (sg.genus : Int) - 2) + (ramificationPoints : Int))

/-- The branch points are the zeros of the discriminant, a section of the power
`n (n - 1)` of the canonical bundle.  Then, in genus at least 2, the genus of the spectral
curve is the dimension of the Hitchin base, as it must be for its Jacobian to be the
fibre. -/
theorem spectralGenus_eq_baseDim {sg : SurfaceGroup} (sc : SpectralCurve sg)
    (hg : 2 ≤ sg.genus) (n : Nat)
    (hn : sc.coveringDegree = n + 1)
    (hr : (sc.ramificationPoints : Int) =
      ((n : Int) + 1) * n * (2 * (sg.genus : Int) - 2)) :
    (sc.spectralGenus : Int) = hitchinBaseDim sg.genus (n + 1) := by
  have h := sc.riemann_hurwitz.toEq
  rw [hn, hr] at h
  rw [hitchinBaseDim_eq _ (by exact_mod_cast hg)]
  push_cast at h
  linarith

/-- The number of branch points is even. -/
theorem ramification_even {sg : SurfaceGroup} (sc : SpectralCurve sg) :
    sc.ramificationPoints % 2 = 0 := by
  have h := sc.riemann_hurwitz.toEq
  have h2 : (sc.coveringDegree : Int) * (2 * (sg.genus : Int) - 2) =
      2 * ((sc.coveringDegree : Int) * ((sg.genus : Int) - 1)) := by ring
  rw [h2] at h
  omega

/-- The spectral curve for rank 2 over a surface of genus 2: a double cover with 4
branch points, of genus 5. -/
noncomputable def genusTwoSpectralCurve : SpectralCurve (surfaceGroup 2) where
  spectralGenus := 5
  coveringDegree := 2
  ramificationPoints := 4
  riemann_hurwitz := Path.stepChain (by decide)

/-- Numbers of a WKB approximation: a spectral curve and two integers, with no relation between
them.  The connection and its expansion in `ℏ` are not recorded. -/
structure WKBApproximation (sg : SurfaceGroup) where
  /-- The spectral curve. -/
  spectralCurve : SpectralCurve sg
  /-- Leading order in `ℏ`. -/
  leadingOrder : Int
  /-- Exponent. -/
  wkbExponent : Int

/-- Stokes data at an irregular singularity, with unipotent factors `1 + sᵢ E`. -/
structure StokesData where
  /-- The multipliers, one for each ray. -/
  stokesMultipliers : List Int
  /-- The multiplier of the formal monodromy. -/
  monodromy : Int
  /-- The product of the Stokes factors is the monodromy. -/
  product_formula : Path monodromy stokesMultipliers.sum

/-- A spectral network on the surface. -/
structure SpectralNetwork (sg : SurfaceGroup) where
  /-- The spectral curve. -/
  spectralCurve : SpectralCurve sg
  /-- Number of walls. -/
  numEdges : Nat
  /-- Number of joints. -/
  numJoints : Nat
  /-- Three walls start at each simple branch point. -/
  edges_from_branch : 3 * spectralCurve.ramificationPoints ≤ numEdges

end CharacterVarieties
end Topology
end Path
end ComputationalPaths
