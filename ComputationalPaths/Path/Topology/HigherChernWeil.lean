/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher Chern-Weil Theory

This module formalizes the algebra of Chern-Weil theory: invariant forms on a
Lie algebra, the Bianchi identity, connections on 2-bundles with their
3-curvature, and Chern and Pontryagin classes up to degree four.

## Mathematical Background

Higher Chern-Weil theory extends classical Chern-Weil theory to higher bundles:
- **Classical Chern-Weil**: invariant polynomials on the Lie algebra 𝔤
  applied to the curvature F give characteristic classes in H*(M; ℝ)
- **Higher Chern-Weil**: for 2-bundles with structure 2-group, curvature data
  includes both F_A (2-form in 𝔤) and H (3-form in 𝔥), giving classes
  in differential cohomology
- **Pontryagin classes**: p_k ∈ H^{4k}(M; ℤ) via the Chern-Weil map
  applied to the curvature of an SO(n)-connection

## What is recorded

A `Connection` gives the connection, its curvature `F` and the derivative `dF` as values at
each point. The structure equation `F = dA + ½[A, A]` isn't recorded; only the Bianchi
identity is assumed. `Path/Homotopy/CharacteristicClass.lean` has Chern-Weil polynomials of
any degree over any commutative ring.

## Main results

- `rotationAlgebra`, `dotForm`: vectors with the cross product, and the invariant form;
  `weighted_not_invariant` shows that a weighted form is not invariant
- `chernWeil_closed`: the Bianchi identity makes the form of the curvature closed
- `chernWeil_gauge_transform`: when the curvature changes by `[g, F]`, the form changes only by
  the term of second order in `g`
- `Connection2.dt_curv3H`: the 3-curvature of a fake flat 2-connection lies in the kernel
- `no_crossed_module_with_zero_map`: the Peiffer identity excludes a map
- `p1_whitney`, `cp2_no_halfP1`: the first Pontryagin class is additive, and that of the
  projective plane can't be halved

## References

- Chern, "Characteristic Classes of Hermitian Manifolds"
- Milnor-Stasheff, "Characteristic Classes"
- Schreiber-Waldorf, "Connections on non-abelian Gerbes and their Holonomy"
- Fiorenza-Schreiber-Stasheff, "Čech Cocycles for Differential Characteristic Classes"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace HigherChernWeil

universe u

/-! ## Lie Algebras and Invariant Polynomials -/

/-- A Lie algebra. -/
structure LieAlgebra where
  /-- The elements. -/
  carrier : Type u
  /-- The bracket. -/
  bracket : carrier → carrier → carrier
  /-- Addition. -/
  add : carrier → carrier → carrier
  /-- Negation. -/
  neg : carrier → carrier
  /-- Zero. -/
  zero : carrier
  /-- The bracket is antisymmetric. -/
  antisymm : ∀ X Y, Path (add (bracket X Y) (bracket Y X)) zero
  /-- The bracket of an element with itself vanishes. -/
  bracket_self : ∀ X, Path (bracket X X) zero
  /-- The Jacobi identity. -/
  jacobi : ∀ X Y Z,
    Path (add (add (bracket X (bracket Y Z)) (bracket Y (bracket Z X)))
      (bracket Z (bracket X Y))) zero
  /-- The bracket is additive in the first argument. -/
  bracket_add_left : ∀ X Y Z, Path (bracket (add X Y) Z) (add (bracket X Z) (bracket Y Z))
  /-- The bracket is additive in the second argument. -/
  bracket_add_right : ∀ X Y Z, Path (bracket X (add Y Z)) (add (bracket X Y) (bracket X Z))
  /-- Addition is commutative. -/
  add_comm : ∀ X Y, Path (add X Y) (add Y X)
  /-- Addition is associative. -/
  add_assoc : ∀ X Y Z, Path (add (add X Y) Z) (add X (add Y Z))
  /-- Zero is neutral. -/
  add_zero : ∀ X, Path (add X zero) X
  /-- The negative is an inverse. -/
  add_neg : ∀ X, Path (add X (neg X)) zero

/-- The elements of a Lie algebra form an abelian group. -/
@[reducible] def LieAlgebra.addCommGroup (𝔤 : LieAlgebra.{u}) : AddCommGroup 𝔤.carrier :=
  letI : Add 𝔤.carrier := ⟨𝔤.add⟩
  letI : Neg 𝔤.carrier := ⟨𝔤.neg⟩
  letI : Zero 𝔤.carrier := ⟨𝔤.zero⟩
  { AddGroup.ofLeftAxioms (fun X Y Z => (𝔤.add_assoc X Y Z).toEq)
      (fun X => (𝔤.add_comm 𝔤.zero X).toEq.trans (𝔤.add_zero X).toEq)
      (fun X => (𝔤.add_comm (𝔤.neg X) X).toEq.trans (𝔤.add_neg X).toEq) with
    add_comm := fun X Y => (𝔤.add_comm X Y).toEq }

/-- The bracket with `X` is a derivation of the bracket.  This is the Jacobi identity
rearranged. -/
theorem LieAlgebra.bracket_derivation (𝔤 : LieAlgebra.{u}) (X Y Z : 𝔤.carrier) :
    𝔤.bracket X (𝔤.bracket Y Z) =
      𝔤.add (𝔤.bracket (𝔤.bracket X Y) Z) (𝔤.bracket Y (𝔤.bracket X Z)) := by
  let _ := 𝔤.addCommGroup
  have swap : ∀ A B : 𝔤.carrier, 𝔤.bracket A B = -(𝔤.bracket B A) := fun A B =>
    eq_neg_of_add_eq_zero_left (𝔤.antisymm A B).toEq
  let adY : 𝔤.carrier →+ 𝔤.carrier :=
    AddMonoidHom.mk' (𝔤.bracket Y) (fun V W => (𝔤.bracket_add_right Y V W).toEq)
  have h1 : 𝔤.bracket (𝔤.bracket X Y) Z = -(𝔤.bracket Z (𝔤.bracket X Y)) := swap _ _
  have h2 : 𝔤.bracket Y (𝔤.bracket X Z) = -(𝔤.bracket Y (𝔤.bracket Z X)) := by
    rw [swap X Z]
    exact map_neg adY (𝔤.bracket Z X)
  have hj : 𝔤.bracket X (𝔤.bracket Y Z) + 𝔤.bracket Y (𝔤.bracket Z X) +
      𝔤.bracket Z (𝔤.bracket X Y) = 0 := (𝔤.jacobi X Y Z).toEq
  show 𝔤.bracket X (𝔤.bracket Y Z) =
    𝔤.bracket (𝔤.bracket X Y) Z + 𝔤.bracket Y (𝔤.bracket X Z)
  rw [h1, h2]
  apply eq_of_sub_eq_zero
  rw [← hj]
  abel

/-- The cross product. -/
def cross (X Y : Int × Int × Int) : Int × Int × Int :=
  (X.2.1 * Y.2.2 - X.2.2 * Y.2.1, X.2.2 * Y.1 - X.1 * Y.2.2, X.1 * Y.2.1 - X.2.1 * Y.1)

/-- Integer vectors with the cross product: the Lie algebra of the rotation group. -/
noncomputable def rotationAlgebra : LieAlgebra.{0} where
  carrier := Int × Int × Int
  bracket := cross
  add := fun X Y => (X.1 + Y.1, X.2.1 + Y.2.1, X.2.2 + Y.2.2)
  neg := fun X => (-X.1, -X.2.1, -X.2.2)
  zero := (0, 0, 0)
  antisymm := fun X Y => Path.stepChain (by ext <;> simp only [cross] <;> ring)
  bracket_self := fun X => Path.stepChain (by ext <;> simp only [cross] <;> ring)
  jacobi := fun X Y Z => Path.stepChain (by ext <;> simp only [cross] <;> ring)
  bracket_add_left := fun X Y Z => Path.stepChain (by ext <;> simp only [cross] <;> ring)
  bracket_add_right := fun X Y Z => Path.stepChain (by ext <;> simp only [cross] <;> ring)
  add_comm := fun X Y => Path.stepChain (by ext <;> ring)
  add_assoc := fun X Y Z => Path.stepChain (by ext <;> ring)
  add_zero := fun X => Path.stepChain (by ext <;> simp)
  add_neg := fun X => Path.stepChain (by ext <;> simp)

/-- An invariant polynomial of degree two: a symmetric form that the Lie algebra
preserves. -/
structure InvariantPolynomial (𝔤 : LieAlgebra.{u}) where
  /-- The form. -/
  poly : 𝔤.carrier → 𝔤.carrier → Int
  /-- It is symmetric. -/
  symmetric : ∀ X Y, Path (poly X Y) (poly Y X)
  /-- It is additive. -/
  poly_add_left : ∀ X Y Z, Path (poly (𝔤.add X Y) Z) (poly X Z + poly Y Z)
  /-- It is invariant. -/
  invariant : ∀ X Y Z, Path (poly (𝔤.bracket X Y) Z + poly Y (𝔤.bracket X Z)) 0

/-- The scalar product, with weights. -/
def weightedDot (a b c : Int) (X Y : Int × Int × Int) : Int :=
  a * (X.1 * Y.1) + b * (X.2.1 * Y.2.1) + c * (X.2.2 * Y.2.2)

/-- The scalar product is invariant under rotations. -/
noncomputable def dotForm : InvariantPolynomial rotationAlgebra where
  poly := weightedDot 1 1 1
  symmetric := fun X Y => Path.stepChain (by
    show weightedDot 1 1 1 X Y = weightedDot 1 1 1 Y X
    unfold weightedDot
    ring)
  poly_add_left := fun X Y Z => Path.stepChain (by
    show weightedDot 1 1 1 (X.1 + Y.1, X.2.1 + Y.2.1, X.2.2 + Y.2.2) Z = _
    unfold weightedDot
    ring)
  invariant := fun X Y Z => Path.stepChain (by
    show weightedDot 1 1 1 (cross X Y) Z + weightedDot 1 1 1 Y (cross X Z) = 0
    unfold weightedDot cross
    ring)

/-- A weighted scalar product is invariant only if the weights agree. -/
theorem weighted_not_invariant (a b c : Int) :
    (∀ X Y Z, weightedDot a b c (cross X Y) Z + weightedDot a b c Y (cross X Z) = 0) ↔
      a = b ∧ b = c := by
  constructor
  · intro h
    have h1 := h (0, 0, 1) (1, 0, 0) (0, 1, 0)
    have h2 := h (1, 0, 0) (0, 1, 0) (0, 0, 1)
    simp [weightedDot, cross] at h1 h2
    omega
  · rintro ⟨rfl, rfl⟩ X Y Z
    unfold weightedDot cross
    ring

namespace InvariantPolynomial

variable {𝔤 : LieAlgebra.{u}} (P : InvariantPolynomial 𝔤)

/-- The form vanishes at zero. -/
theorem poly_zero_left (Z : 𝔤.carrier) : P.poly 𝔤.zero Z = 0 := by
  have h := (P.poly_add_left 𝔤.zero 𝔤.zero Z).toEq
  rw [(𝔤.add_zero 𝔤.zero).toEq] at h
  omega

/-- The form of `[X, Y]` with `Y` vanishes. -/
theorem poly_bracket_self (X Y : 𝔤.carrier) : P.poly (𝔤.bracket X Y) Y = 0 := by
  have h1 := (P.invariant X Y Y).toEq
  have h2 := (P.symmetric Y (𝔤.bracket X Y)).toEq
  omega

/-- The 3-form `P([X, Y], Z)` changes sign when `Y` and `Z` change places. -/
theorem cartan_swap (X Y Z : 𝔤.carrier) :
    P.poly (𝔤.bracket X Y) Z = - P.poly (𝔤.bracket X Z) Y := by
  have h1 := (P.invariant X Y Z).toEq
  have h2 := (P.symmetric Y (𝔤.bracket X Z)).toEq
  omega

/-- The first variation of `P(F, F)` when `F` changes by `δ`. -/
def variation (F δ : 𝔤.carrier) : Int :=
  P.poly δ F + P.poly F δ

/-- The form of `F + δ` is that of `F`, the first variation, and a term of second order. -/
noncomputable def poly_add_self (F δ : 𝔤.carrier) :
    Path (P.poly (𝔤.add F δ) (𝔤.add F δ)) (P.poly F F + P.variation F δ + P.poly δ δ) :=
  Path.stepChain (by
    have h1 := (P.poly_add_left F δ (𝔤.add F δ)).toEq
    have h2 := (P.symmetric F (𝔤.add F δ)).toEq
    have h3 := (P.symmetric δ (𝔤.add F δ)).toEq
    have h4 := (P.poly_add_left F δ F).toEq
    have h5 := (P.poly_add_left F δ δ).toEq
    unfold variation
    omega)

end InvariantPolynomial

/-! ## Connections and Curvature -/

/-- The values of a connection, of its curvature and of the derivative of the curvature, at
each point. -/
structure Connection (𝔤 : LieAlgebra.{u}) where
  /-- The points. -/
  base : Type u
  /-- The connection. -/
  connForm : base → 𝔤.carrier
  /-- The curvature. -/
  curvature : base → 𝔤.carrier
  /-- The derivative of the curvature. -/
  dCurv : base → 𝔤.carrier
  /-- The Bianchi identity `dF + [A, F] = 0`. -/
  bianchi : ∀ x, Path (𝔤.add (dCurv x) (𝔤.bracket (connForm x) (curvature x))) 𝔤.zero

/-- The Chern-Weil form `P(F, F)` is closed: `P(dF, F) + P(F, dF) = 0`. -/
noncomputable def chernWeil_closed {𝔤 : LieAlgebra.{u}} (P : InvariantPolynomial 𝔤)
    (A : Connection 𝔤) (x : A.base) :
    Path (P.poly (A.dCurv x) (A.curvature x) + P.poly (A.curvature x) (A.dCurv x)) 0 :=
  Path.stepChain (by
    have h1 := (P.poly_add_left (A.dCurv x) (𝔤.bracket (A.connForm x) (A.curvature x))
      (A.curvature x)).toEq
    rw [(A.bianchi x).toEq, P.poly_zero_left, P.poly_bracket_self] at h1
    have h2 := (P.symmetric (A.curvature x) (A.dCurv x)).toEq
    omega)

/-- The curvature after an infinitesimal gauge transformation: `F + [g, F]`. -/
def Connection.gaugeCurvature {𝔤 : LieAlgebra.{u}} (A : Connection 𝔤) (g : 𝔤.carrier)
    (x : A.base) : 𝔤.carrier :=
  𝔤.add (A.curvature x) (𝔤.bracket g (A.curvature x))

/-- By invariance the first variation of `P(F, F)` under a gauge transformation is 0, so the
form of the transformed curvature differs from `P(F, F)` only by `P([g, F], [g, F])`, which
is of second order in `g`. -/
noncomputable def chernWeil_gauge_transform {𝔤 : LieAlgebra.{u}} (P : InvariantPolynomial 𝔤)
    (A : Connection 𝔤) (g : 𝔤.carrier) (x : A.base) :
    Path (P.poly (A.gaugeCurvature g x) (A.gaugeCurvature g x))
      (P.poly (A.curvature x) (A.curvature x) +
        P.poly (𝔤.bracket g (A.curvature x)) (𝔤.bracket g (A.curvature x))) :=
  Path.trans (P.poly_add_self (A.curvature x) (𝔤.bracket g (A.curvature x)))
    (Path.stepChain (by
      have h : P.variation (A.curvature x) (𝔤.bracket g (A.curvature x)) = 0 :=
        (P.invariant g (A.curvature x) (A.curvature x)).toEq
      rw [h, Int.add_zero]))

/-! ## Higher Chern-Weil Theory for 2-Bundles -/

/-- A differential crossed module.  The action is additive in both arguments and acts by
derivations.  The remaining law of an action, that the action of `[X, X']` is the commutator
of the actions of `X` and `X'`, is left out. -/
structure DiffCrossedModule2 where
  /-- The Lie algebra of the 1-form. -/
  gAlg : LieAlgebra.{u}
  /-- The Lie algebra of the 2-form. -/
  hAlg : LieAlgebra.{u}
  /-- The map between them. -/
  dt : hAlg.carrier → gAlg.carrier
  /-- The action. -/
  dact : gAlg.carrier → hAlg.carrier → hAlg.carrier
  /-- The action is additive in the Lie algebra that acts. -/
  dact_add_left : ∀ X X' Y, Path (dact (gAlg.add X X') Y) (hAlg.add (dact X Y) (dact X' Y))
  /-- The action is additive in the Lie algebra it acts on. -/
  dact_add_right : ∀ X Y Y', Path (dact X (hAlg.add Y Y')) (hAlg.add (dact X Y) (dact X Y'))
  /-- The action is by derivations. -/
  dact_bracket : ∀ X Y Y', Path (dact X (hAlg.bracket Y Y'))
    (hAlg.add (hAlg.bracket (dact X Y) Y') (hAlg.bracket Y (dact X Y')))
  /-- The map is additive. -/
  dt_add : ∀ X Y, Path (dt (hAlg.add X Y)) (gAlg.add (dt X) (dt Y))
  /-- The map respects the brackets. -/
  dt_bracket : ∀ X Y, Path (dt (hAlg.bracket X Y)) (gAlg.bracket (dt X) (dt Y))
  /-- The map is equivariant. -/
  inf_equiv : ∀ X Y, Path (dt (dact X Y)) (gAlg.bracket X (dt Y))
  /-- The Peiffer identity. -/
  inf_peiffer : ∀ Y₁ Y₂, Path (dact (dt Y₁) Y₂) (hAlg.bracket Y₁ Y₂)

/-- The identity of a Lie algebra, with the adjoint action. -/
noncomputable def identityCrossedModule (𝔤 : LieAlgebra.{u}) : DiffCrossedModule2.{u} where
  gAlg := 𝔤
  hAlg := 𝔤
  dt := fun X => X
  dact := 𝔤.bracket
  dact_add_left := 𝔤.bracket_add_left
  dact_add_right := 𝔤.bracket_add_right
  dact_bracket := fun X Y Z => Path.stepChain (𝔤.bracket_derivation X Y Z)
  dt_add := fun _ _ => Path.refl _
  dt_bracket := fun _ _ => Path.refl _
  inf_equiv := fun _ _ => Path.refl _
  inf_peiffer := fun _ _ => Path.refl _

/-- The bracket depends only on the image of its first argument, so the kernel of the map is
central. -/
theorem DiffCrossedModule2.bracket_eq_of_dt_eq (M : DiffCrossedModule2.{u})
    (Y Y' Z : M.hAlg.carrier) (h : M.dt Y = M.dt Y') :
    M.hAlg.bracket Y Z = M.hAlg.bracket Y' Z := by
  rw [← (M.inf_peiffer Y Z).toEq, ← (M.inf_peiffer Y' Z).toEq, h]

/-- The zero map from the rotation algebra is not part of a crossed module, because the
rotation algebra is not abelian. -/
theorem no_crossed_module_with_zero_map (M : DiffCrossedModule2.{0})
    (hM : M.hAlg = rotationAlgebra) : ¬ ∀ Y Y', M.dt Y = M.dt Y' := by
  intro hz
  have hb : ∀ Y Y' Z, M.hAlg.bracket Y Z = M.hAlg.bracket Y' Z :=
    fun Y Y' Z => M.bracket_eq_of_dt_eq Y Y' Z (hz Y Y')
  have key : ∀ 𝔥 : LieAlgebra.{0}, 𝔥 = rotationAlgebra →
      (∀ Y Y' Z : 𝔥.carrier, 𝔥.bracket Y Z = 𝔥.bracket Y' Z) → False := by
    rintro 𝔥 rfl h
    have h1 : cross (1, 0, 0) (0, 1, 0) = cross (0, 0, 0) (0, 1, 0) :=
      h ((1 : Int), (0 : Int), (0 : Int)) ((0 : Int), (0 : Int), (0 : Int))
        ((0 : Int), (1 : Int), (0 : Int))
    exact absurd h1 (by decide)
  exact key M.hAlg hM hb

/-- A 2-connection with vanishing fake curvature. -/
structure Connection2 (M : DiffCrossedModule2.{u}) where
  /-- The connection given by the 1-form. -/
  conn : Connection M.gAlg
  /-- The 2-form. -/
  connB : conn.base → M.hAlg.carrier
  /-- Its derivative. -/
  dB : conn.base → M.hAlg.carrier
  /-- The 3-curvature. -/
  curv3H : conn.base → M.hAlg.carrier
  /-- The fake curvature vanishes: `F = t(B)`. -/
  fake_flat : ∀ x, Path (conn.curvature x) (M.dt (connB x))
  /-- The derivative of this equation: `dF = t(dB)`. -/
  fake_flat_deriv : ∀ x, Path (conn.dCurv x) (M.dt (dB x))
  /-- The 3-curvature is `H = dB + A ▷ B`. -/
  curv3H_eq : ∀ x, Path (curv3H x)
    (M.hAlg.add (dB x) (M.dact (conn.connForm x) (connB x)))

/-- The 3-curvature lies in the kernel of `t`. -/
noncomputable def Connection2.dt_curv3H {M : DiffCrossedModule2.{u}} (C : Connection2 M)
    (x : C.conn.base) : Path (M.dt (C.curv3H x)) M.gAlg.zero :=
  Path.stepChain (by
    rw [(C.curv3H_eq x).toEq, (M.dt_add _ _).toEq, (M.inf_equiv _ _).toEq,
      ← (C.fake_flat x).toEq, ← (C.fake_flat_deriv x).toEq]
    exact (C.conn.bianchi x).toEq)

/-- For the identity crossed module the 3-curvature vanishes. -/
theorem curv3H_identity {𝔤 : LieAlgebra.{u}} (C : Connection2 (identityCrossedModule 𝔤))
    (x : C.conn.base) : C.curv3H x = 𝔤.zero :=
  (C.dt_curv3H x).toEq

/-! ## Chern Classes -/

/-- The Chern classes of a complex bundle in degrees two and four. -/
structure ChernClasses (R : Type u) where
  /-- The first class. -/
  c1 : R
  /-- The second class. -/
  c2 : R

namespace ChernClasses

variable {R : Type u} [CommRing R]

/-- A line bundle has no second class. -/
def line (x : R) : ChernClasses R := ⟨x, 0⟩

/-- The Whitney sum formula. -/
def add (E F : ChernClasses R) : ChernClasses R :=
  ⟨E.c1 + F.c1, E.c2 + E.c1 * F.c1 + F.c2⟩

/-- The first Pontryagin class `c₁² - 2 c₂`. -/
def p1 (E : ChernClasses R) : R :=
  E.c1 * E.c1 - 2 * E.c2

/-- The first Pontryagin class is additive. -/
noncomputable def p1_whitney (E F : ChernClasses R) : Path (E.add F).p1 (E.p1 + F.p1) :=
  Path.stepChain (by
    unfold p1 add
    ring)

/-- For a sum of two line bundles it is the sum of the squares of the roots. -/
noncomputable def p1_roots (x y : R) : Path ((line x).add (line y)).p1 (x * x + y * y) :=
  Path.stepChain (by
    simp only [p1, add, line]
    ring)

end ChernClasses

/-- Without the term `- 2 c₂` the class would not be additive. -/
theorem c1_sq_not_additive :
    ¬ ∀ E F : ChernClasses Int,
      (E.add F).c1 * (E.add F).c1 = E.c1 * E.c1 + F.c1 * F.c1 := by
  intro h
  exact absurd (h (ChernClasses.line 1) (ChernClasses.line 1)) (by decide)

/-! ## Pontryagin Classes -/

/-- Half of the first Pontryagin class. -/
structure HalfP1 {R : Type u} [CommRing R] (E : ChernClasses R) where
  /-- The class. -/
  halfClass : R
  /-- Its double is the first Pontryagin class. -/
  double_is_p1 : Path (halfClass + halfClass) E.p1

/-- If the first Chern class vanishes, it is `- c₂`. -/
noncomputable def halfP1OfSpecial {R : Type u} [CommRing R] (E : ChernClasses R)
    (h : Path E.c1 0) : HalfP1 E where
  halfClass := -E.c2
  double_is_p1 := Path.stepChain (by
    unfold ChernClasses.p1
    rw [h.toEq]
    ring)

/-- The tangent bundle of the projective plane has the classes of three line bundles of
degree 1. -/
def cp2 : ChernClasses Int :=
  ((ChernClasses.line 1).add (ChernClasses.line 1)).add (ChernClasses.line 1)

/-- Its first Pontryagin number is 3. -/
theorem cp2_p1 : cp2.c1 = 3 ∧ cp2.c2 = 3 ∧ cp2.p1 = 3 := by
  decide

/-- So there is no half of it. -/
theorem cp2_no_halfP1 (h : HalfP1 cp2) : False := by
  have h1 := h.double_is_p1.toEq
  rw [cp2_p1.2.2] at h1
  omega

end HigherChernWeil
end Topology
end Path
end ComputationalPaths
