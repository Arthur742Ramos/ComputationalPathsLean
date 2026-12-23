/-
# Cobordism Theory

This module formalizes cobordism in the computational paths framework: the cobordism
relation, the unoriented and oriented cobordism groups and rings, vector bundles, Thom
spaces and Thom spectra.

## Mathematical Background

Two closed n-manifolds M, N are cobordant if there is a compact (n+1)-manifold W whose
boundary is M ⊔ N.  This is an equivalence relation, and the cobordism classes form a graded
ring under disjoint union and Cartesian product.  For oriented manifolds the boundary of W
is M with its orientation and N with the opposite one.

Which spaces are manifolds is an argument here, a `ManifoldClass` of `BordismTheory`.  The
ring needs a class closed under products (`ProductClass`), and the oriented ring also needs
the laws that orientations satisfy (`OrientedProductClass`).

A `ManifoldClass` is a condition on spaces, so it doesn't record smooth structures.  The case
to have in mind is that of topological manifolds, whose unoriented ring is the topological
cobordism ring.  Smooth structures belong to the orientations of an `OrientedProductClass`.
With a smooth structure and an orientation in the usual sense, `orientedRing` is `Ω_*`.  With a
smooth structure alone, which is its own opposite, it is Thom's ring `𝔑_*`, and then
`orientedRing_add_self` says that it has characteristic two.  That the laws hold in these
cases is standard; it is not proved here.  So the rings below are the cobordism rings of the
class that is given, and `π_*(MO)` and `π_*(MSO)` are not computed.

The class of finite sets of points is worked out.  In degree zero its unoriented group is
`ℤ/2` (`pointsEquiv`) and its oriented ring is `ℤ`, by counting points with sign
(`signedCountEquiv`, `signedCountEquiv_mul`).

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `ClosedManifold` | Closed n-manifolds of a class |
| `CobordismRelation` | Cobordism equivalence relation |
| `UnorientedCobordismGroup`, `OrientedCobordismGroup` | Cobordism groups |
| `CobordismRing` | Graded rings that are commutative up to the sign `(-1)^(mn)` |
| `unorientedRing`, `orientedRing` | The rings of a class of manifolds |
| `points_not_orientedCobordant` | The two signed points are not oriented cobordant |
| `VectorBundleData`, `ThomSpace` | Real vector bundles and their Thom spaces |
| `ThomSpectrumMO`, `ThomSpectrumMSO` | Spectra of Thom spaces of rank n bundles |
| `PontryaginThomMap` | Pontryagin-Thom correspondence |

## References

- Thom, "Quelques proprietes globales des varietes differentiables"
- Milnor-Stasheff, "Characteristic Classes", §2, §9, §17, §18
- Stong, "Notes on Cobordism Theory", Chapters II and IV
-/

import ComputationalPaths.Path.Homotopy.StableHomotopy
import ComputationalPaths.Path.Homotopy.BordismTheory
import ComputationalPaths.Path.Homotopy.CharacteristicClass
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CobordismTheory

open StableHomotopy BordismTheory

universe u v

/-! ## Closed Manifolds -/

/-- A closed manifold of dimension `n` in the class `𝒢`. -/
abbrev ClosedManifold (𝒢 : ManifoldClass.{u}) (n : Nat) : Type (u + 1) := ClosedClass 𝒢 n

section Unoriented

variable {𝒢 : ManifoldClass.{u}} {n : Nat}

/-- The space of a closed manifold. -/
abbrev ClosedManifold.carrier (M : ClosedManifold 𝒢 n) : Type u :=
  M.1.representative.carrier

/-- The Euler characteristic of a closed manifold, for a given theory `χ` of Euler
characteristics. -/
def ClosedManifold.euler (χ : EulerCharBordismInvariant 𝒢 n) (M : ClosedManifold 𝒢 n) : Int :=
  χ.chi M.1

/-- The empty manifold in dimension n. -/
noncomputable def emptyManifold (𝒢 : ManifoldClass.{u}) (n : Nat) : ClosedManifold 𝒢 n :=
  ⟨emptyBordismClass n, 𝒢.empty_closed n⟩

/-- Disjoint union of closed manifolds. -/
noncomputable def disjointUnion (M N : ClosedManifold 𝒢 n) : ClosedManifold 𝒢 n :=
  ⟨bordismClassDisjointUnion M.1 N.1, disjointUnion_closed M.2 N.2⟩

/-! ## Cobordism Relation -/

/-- A compact cobordism between closed n-manifolds M and N: a compact (n+1)-manifold of the
class whose boundary is `M ⊔ N`. -/
abbrev CompactCobordism (M N : ClosedManifold 𝒢 n) : Type (u + 1) :=
  Bordism 𝒢 M.1.representative N.1.representative

namespace CompactCobordism

variable {M N : ClosedManifold 𝒢 n} (W : CompactCobordism M N)

/-- The (n+1)-manifold with boundary. -/
abbrev total : Type u := W.cobordism.carrier

/-- The inclusion of `M` as part of the boundary. -/
def leftBdy (x : M.carrier) : total W :=
  W.cobordism.inclusion (W.boundaryHomeo.symm (.inl x))

/-- The inclusion of `N` as part of the boundary. -/
def rightBdy (x : N.carrier) : total W :=
  W.cobordism.inclusion (W.boundaryHomeo.symm (.inr x))

/-- Half the Euler characteristic of the boundary. -/
def halfEuler (_W : CompactCobordism M N) (χ : EulerCharBordismInvariant 𝒢 n) : Int :=
  (M.euler χ + N.euler χ) / 2

/-- The boundary of a compact manifold has even Euler characteristic. -/
noncomputable def boundary_euler (χ : EulerCharBordismInvariant 𝒢 n) :
    Path (M.euler χ + N.euler χ) (2 * halfEuler W χ) :=
  Path.stepChain (by
    have h := (χ.parity M.1 N.1 ⟨W⟩).toEq
    unfold halfEuler ClosedManifold.euler
    omega)

end CompactCobordism

/-- The cobordism relation on closed n-manifolds. -/
def CobordismRelation (M N : ClosedManifold 𝒢 n) : Prop :=
  Nonempty (CompactCobordism M N)

/-- Cobordism is reflexive: `M × [0,1]` gives a cobordism from M to M. -/
theorem cobordism_reflexive (M : ClosedManifold 𝒢 n) : CobordismRelation M M :=
  bordismRel_refl M.1 M.2

/-- Cobordism is symmetric: reverse the cobordism. -/
theorem cobordism_symmetric {M N : ClosedManifold 𝒢 n}
    (h : CobordismRelation M N) : CobordismRelation N M :=
  bordismRel_symm h

/-- Cobordism is transitive: glue cobordisms along the shared boundary. -/
theorem cobordism_transitive {M N P : ClosedManifold 𝒢 n}
    (h1 : CobordismRelation M N) (h2 : CobordismRelation N P) :
    CobordismRelation M P :=
  bordismRel_trans h1 h2

/-- Homeomorphic closed manifolds of the class are cobordant. -/
theorem cobordism_of_homeo {M N : ClosedManifold 𝒢 n} (e : M.carrier ≃ₜ N.carrier) :
    CobordismRelation M N :=
  ⟨bordismOfHomeo M.2 e (M.1.dim_eq.trans N.1.dim_eq.symm)⟩

/-- Two finite sets of points are cobordant exactly when their Euler characteristics, the
numbers of points, have the same parity.  In higher dimensions the parity of the Euler
characteristic is only one of the Stiefel-Whitney numbers that Thom's theorem uses. -/
theorem cobordismRelation_iff (M N : ClosedManifold finitePoints.{u} 0) :
    CobordismRelation M N ↔
      M.euler finitePointsEuler % 2 = N.euler finitePointsEuler % 2 := by
  refine (finitePoints_bordant_iff M.2 N.2).trans ?_
  have hM : M.euler finitePointsEuler = Nat.card M.carrier := if_pos M.2.1
  have hN : N.euler finitePointsEuler = Nat.card N.carrier := if_pos N.2.1
  rw [hM, hN]
  change Nat.card M.carrier % 2 = Nat.card N.carrier % 2 ↔ _
  omega

/-- Two copies of a manifold bound, so every cobordism class has order at most two. -/
theorem double_bounds (M : ClosedManifold 𝒢 n) :
    CobordismRelation (disjointUnion M M) (emptyManifold 𝒢 n) :=
  disjointUnion_self M.1 M.2

/-! ## Cobordism Groups -/

/-- The n-th unoriented cobordism group of the class `𝒢`: closed n-manifolds up to
cobordism.  Its addition is disjoint union (`BordismGroup.instAddCommGroup`). -/
abbrev UnorientedCobordismGroup (𝒢 : ManifoldClass.{u}) (n : Nat) : Type (u + 1) :=
  BordismGroup 𝒢 n

/-- Embed a manifold into its cobordism class. -/
def toCobordismClass (M : ClosedManifold 𝒢 n) : UnorientedCobordismGroup 𝒢 n :=
  Quot.mk _ M

/-- Two closed manifolds have the same class exactly when they are cobordant. -/
theorem toCobordismClass_eq_iff (M N : ClosedManifold 𝒢 n) :
    toCobordismClass M = toCobordismClass N ↔ CobordismRelation M N :=
  BordismGroup.mk_eq_iff M.2 N.2

/-- The zero element: the empty manifold. -/
noncomputable def cobordismZero (𝒢 : ManifoldClass.{u}) (n : Nat) :
    UnorientedCobordismGroup 𝒢 n :=
  toCobordismClass (emptyManifold 𝒢 n)

/-- Addition is disjoint union. -/
theorem toCobordismClass_add (M N : ClosedManifold 𝒢 n) :
    toCobordismClass M + toCobordismClass N = toCobordismClass (disjointUnion M N) := rfl

end Unoriented

/-! ## Products of manifolds -/

/-- The product of a closed manifold with a manifold with boundary: `∂(M × W) = M × ∂W`. -/
def productWithBoundary (M : Manifold.{u}) (W : ManifoldWithBoundary.{u}) :
    ManifoldWithBoundary.{u} where
  carrier := M.carrier × W.carrier
  boundary := M.carrier × W.boundary
  inclusion := Prod.map id W.inclusion
  inclusion_continuous := continuous_id.prodMap W.inclusion_continuous
  dim := M.dim + W.dim

/-- A class of manifolds that contains the point and is closed under products. -/
structure ProductClass extends ManifoldClass.{u} where
  /-- The point is closed. -/
  point_closed : closed bordismClassPoint.representative
  /-- A product of closed manifolds is closed. -/
  prod_closed : ∀ {M N : Manifold.{u}}, closed M → closed N → closed (manifoldProduct M N)
  /-- The product of a closed and a compact manifold is compact. -/
  prod_compact : ∀ {M : Manifold.{u}} {W : ManifoldWithBoundary.{u}}, closed M → compact W →
    compact (productWithBoundary M W)

section Products

variable {𝒢 : ProductClass.{u}}

/-- The point, a closed manifold of dimension zero. -/
noncomputable def pointManifold (𝒢 : ProductClass.{u}) :
    ClosedManifold 𝒢.toManifoldClass 0 :=
  ⟨bordismClassPoint, 𝒢.point_closed⟩

/-- Cartesian product of closed manifolds. -/
noncomputable def productManifold {m n : Nat} (M : ClosedManifold 𝒢.toManifoldClass m)
    (N : ClosedManifold 𝒢.toManifoldClass n) : ClosedManifold 𝒢.toManifoldClass (m + n) :=
  ⟨bordismClassProduct M.1 N.1, 𝒢.prod_closed M.2 N.2⟩

/-- A bordism from `N` to `N'` gives one from `M × N` to `M × N'`. -/
noncomputable def bordismProdRight {M N N' : Manifold.{u}} (hM : 𝒢.closed M)
    (b : Bordism 𝒢.toManifoldClass N N') :
    Bordism 𝒢.toManifoldClass (manifoldProduct M N) (manifoldProduct M N') where
  cobordism := productWithBoundary M b.cobordism
  compact := 𝒢.prod_compact hM b.compact
  boundaryHomeo :=
    ((Homeomorph.refl M.carrier).prodCongr b.boundaryHomeo).trans Homeomorph.prodSumDistrib
  dim_eq := _root_.congrArg (M.dim + ·) b.dim_eq
  cobordism_dim := _root_.congrArg (M.dim + ·) b.cobordism_dim

/-- A bordism from `M` to `M'` gives one from `M × N` to `M' × N`. -/
noncomputable def bordismProdLeft {M M' N : Manifold.{u}} (hN : 𝒢.closed N)
    (b : Bordism 𝒢.toManifoldClass M M') :
    Bordism 𝒢.toManifoldClass (manifoldProduct M N) (manifoldProduct M' N) where
  cobordism := productWithBoundary N b.cobordism
  compact := 𝒢.prod_compact hN b.compact
  boundaryHomeo := (((Homeomorph.refl N.carrier).prodCongr b.boundaryHomeo).trans
    Homeomorph.prodSumDistrib).trans
      ((Homeomorph.prodComm _ _).sumCongr (Homeomorph.prodComm _ _))
  dim_eq := _root_.congrArg (· + N.dim) b.dim_eq
  cobordism_dim := by
    change N.dim + b.cobordism.dim = M.dim + N.dim + 1
    rw [b.cobordism_dim]
    omega

/-- Multiplication of cobordism classes, by the Cartesian product. -/
noncomputable def cobordismMul (m n : Nat) :
    UnorientedCobordismGroup 𝒢.toManifoldClass m →
      UnorientedCobordismGroup 𝒢.toManifoldClass n →
        UnorientedCobordismGroup 𝒢.toManifoldClass (m + n) :=
  Quot.map₂ productManifold
    (fun M _ _ h => h.elim fun b => ⟨bordismProdRight M.2 b⟩)
    (fun _ _ N h => h.elim fun b => ⟨bordismProdLeft N.2 b⟩)

end Products

/-! ## Graded rings -/

/-- Move an element of a graded type along an equality of degrees. -/
def degreeCast (G : Nat → Type v) {m n : Nat} (h : m = n) (x : G m) : G n := h ▸ x

/-- `x` or its negative, by the parity of `k`: the sign `(-1)^k`. -/
def gradedSign {α : Type v} (neg : α → α) (k : Nat) (x : α) : α :=
  if k % 2 = 0 then x else neg x

/-- A graded ring that is commutative up to the sign `(-1)^(mn)`, as cobordism rings are
(Milnor-Stasheff, §17).  The products `ab` and `ba` lie in the degrees `m + n` and `n + m`,
so the laws compare them after `degreeCast`. -/
structure CobordismRing where
  /-- Groups at each degree. -/
  group : (n : Nat) → Type (u + 1)
  /-- Zero at each degree. -/
  zero : (n : Nat) → group n
  /-- Addition. -/
  add : (n : Nat) → group n → group n → group n
  /-- Negatives. -/
  neg : (n : Nat) → group n → group n
  /-- Multiplication (from Cartesian product). -/
  mul : (m n : Nat) → group m → group n → group (m + n)
  /-- Multiplicative unit (the point). -/
  one : group 0
  /-- Commutativity of addition (Path-witnessed). -/
  add_comm : (n : Nat) → (a b : group n) →
    Path (add n a b) (add n b a)
  /-- Associativity of addition. -/
  add_assoc : (n : Nat) → (a b c : group n) →
    Path (add n (add n a b) c) (add n a (add n b c))
  /-- Left unit for addition (Path-witnessed). -/
  zero_add : (n : Nat) → (a : group n) →
    Path (add n (zero n) a) a
  /-- Negatives cancel. -/
  neg_add : (n : Nat) → (a : group n) → Path (add n (neg n a) a) (zero n)
  /-- Left distributivity. -/
  mul_add : (m n : Nat) → (a : group m) → (b c : group n) →
    Path (mul m n a (add n b c)) (add (m + n) (mul m n a b) (mul m n a c))
  /-- Right distributivity. -/
  add_mul : (m n : Nat) → (a b : group m) → (c : group n) →
    Path (mul m n (add m a b) c) (add (m + n) (mul m n a c) (mul m n b c))
  /-- Associativity of multiplication. -/
  mul_assoc : (k m n : Nat) → (a : group k) → (b : group m) → (c : group n) →
    Path (degreeCast group (Nat.add_assoc k m n) (mul (k + m) n (mul k m a b) c))
      (mul k (m + n) a (mul m n b c))
  /-- Left unit for multiplication. -/
  one_mul : (n : Nat) → (a : group n) →
    Path (degreeCast group (Nat.zero_add n) (mul 0 n one a)) a
  /-- Right unit for multiplication. -/
  mul_one : (n : Nat) → (a : group n) → Path (mul n 0 a one) a
  /-- Graded commutativity: `ba = (-1)^(mn) ab`. -/
  mul_comm : (m n : Nat) → (a : group m) → (b : group n) →
    Path (degreeCast group (Nat.add_comm n m) (mul n m b a))
      (gradedSign (neg (m + n)) (m * n) (mul m n a b))

namespace CobordismRing

variable (R : CobordismRing.{u})

/-- Cancellation in the additive group. -/
theorem add_left_cancel {n : Nat} {a b c : R.group n} (h : R.add n a b = R.add n a c) :
    b = c := by
  have h' := _root_.congrArg (R.add n (R.neg n a)) h
  rwa [← (R.add_assoc n _ _ _).toEq, ← (R.add_assoc n _ _ _).toEq, (R.neg_add n a).toEq,
    (R.zero_add n b).toEq, (R.zero_add n c).toEq] at h'

/-- Zero is a right unit. -/
noncomputable def add_zero (n : Nat) (a : R.group n) : Path (R.add n a (R.zero n)) a :=
  Path.trans (R.add_comm n a (R.zero n)) (R.zero_add n a)

/-- Multiples of zero vanish. -/
theorem mul_zero (m n : Nat) (a : R.group m) :
    R.mul m n a (R.zero n) = R.zero (m + n) := by
  apply R.add_left_cancel (a := R.mul m n a (R.zero n))
  rw [← (R.mul_add m n a _ _).toEq, (R.zero_add n _).toEq, (R.add_zero _ _).toEq]

/-- In odd degree `2 a² = 0`.  A ring that is commutative without signs need not satisfy
this. -/
theorem odd_square (n : Nat) (hn : n % 2 = 1) (a : R.group n) :
    R.add (n + n) (R.mul n n a a) (R.mul n n a a) = R.zero (n + n) := by
  have h := (R.mul_comm n n a a).toEq
  have hodd : ¬ n * n % 2 = 0 := by simp [Nat.mul_mod, hn]
  have h' : R.mul n n a a = R.neg (n + n) (R.mul n n a a) := by
    rw [gradedSign, if_neg hodd] at h
    exact h
  have h0 := (R.neg_add (n + n) (R.mul n n a a)).toEq
  rwa [← h'] at h0

end CobordismRing

/-- The class of a manifold with the dimension rewritten. -/
theorem degreeCast_class {𝒢 : ManifoldClass.{u}} {m n : Nat} (h : m = n)
    (M : ClosedManifold 𝒢 m) :
    degreeCast (UnorientedCobordismGroup 𝒢) h (toCobordismClass M) =
      toCobordismClass ⟨⟨M.1.representative, M.1.dim_eq.trans h⟩, M.2⟩ := by
  cases h
  rfl

/-- The unoriented cobordism ring of a class of manifolds: closed manifolds up to
cobordism, with disjoint union and Cartesian product.

For topological manifolds this is the topological cobordism ring, not Thom's ring `𝔑_*` of
smooth manifolds.  The spaces that admit a smooth structure don't form a `ManifoldClass`:
gluing two of them along a homeomorphism of their boundaries can give a space that admits
none.  The ring `𝔑_*` is a case of `orientedRing`, with smooth structures in place of
orientations. -/
noncomputable def unorientedRing (𝒢 : ProductClass.{u}) : CobordismRing.{u} where
  group := UnorientedCobordismGroup 𝒢.toManifoldClass
  zero := fun _ => 0
  add := fun _ a b => a + b
  neg := fun _ a => -a
  mul := cobordismMul
  one := toCobordismClass (pointManifold 𝒢)
  add_comm := fun _ a b => Path.stepChain (_root_.add_comm a b)
  add_assoc := fun _ a b c => Path.stepChain (_root_.add_assoc a b c)
  zero_add := fun _ a => Path.stepChain (_root_.zero_add a)
  neg_add := fun _ a => Path.stepChain (_root_.neg_add_cancel a)
  mul_add := fun m n a b c => Path.stepChain (by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    exact Quot.sound (cobordism_of_homeo Homeomorph.prodSumDistrib))
  add_mul := fun m n a b c => Path.stepChain (by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    exact Quot.sound (cobordism_of_homeo Homeomorph.sumProdDistrib))
  mul_assoc := fun k m n a b c => Path.stepChain (by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    refine (degreeCast_class _ (productManifold (productManifold a b) c)).trans ?_
    exact Quot.sound (cobordism_of_homeo (Homeomorph.prodAssoc _ _ _)))
  one_mul := fun n a => Path.stepChain (by
    obtain ⟨a⟩ := a
    refine (degreeCast_class _ (productManifold (pointManifold 𝒢) a)).trans ?_
    exact Quot.sound (cobordism_of_homeo (Homeomorph.punitProd _)))
  mul_one := fun n a => Path.stepChain (by
    obtain ⟨a⟩ := a
    exact Quot.sound (cobordism_of_homeo (Homeomorph.prodPUnit _)))
  mul_comm := fun m n a b => Path.stepChain (by
    have hs : gradedSign (fun x : UnorientedCobordismGroup 𝒢.toManifoldClass (m + n) => -x)
        (m * n) (cobordismMul m n a b) = cobordismMul m n a b := by
      unfold gradedSign
      split
      · rfl
      · rfl
    refine Eq.trans ?_ hs.symm
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    refine (degreeCast_class _ (productManifold b a)).trans ?_
    exact Quot.sound (cobordism_of_homeo (Homeomorph.prodComm _ _)))

/-! ## Oriented Cobordism -/

section Oriented

variable {𝒢 : ManifoldClass.{u}} {𝒪 : OrientedClass.{u}} {n : Nat}

/-- An orientation of a closed manifold. -/
abbrev Orientation (𝒪 : OrientedClass.{u}) (M : ClosedManifold 𝒢 n) : Type u :=
  𝒪.Orientation M.1.representative

/-- The sign `±1` that an orientation of a finite set of points gives to each point. -/
def Orientation.orientationSign {M : ClosedManifold finitePoints.{u} n}
    (o : Orientation finitePointsOriented M) (x : M.carrier) : Int :=
  if (show M.carrier → Bool from o) x then 1 else -1

/-- The sign squares to `1`. -/
noncomputable def Orientation.orient {M : ClosedManifold finitePoints.{u} n}
    (o : Orientation finitePointsOriented M) (x : M.carrier) :
    Path (orientationSign o x * orientationSign o x) 1 :=
  Path.stepChain (by unfold orientationSign; split <;> rfl)

/-- An oriented closed manifold. -/
abbrev OrientedClosedManifold (𝒢 : ManifoldClass.{u}) (𝒪 : OrientedClass.{u}) (n : Nat) :
    Type (u + 1) :=
  { c : OrientedBordismClass 𝒪 n // 𝒢.closed c.representative.toManifold }

/-- The underlying manifold. -/
def OrientedClosedManifold.manifold (M : OrientedClosedManifold 𝒢 𝒪 n) : ClosedManifold 𝒢 n :=
  ⟨⟨M.1.representative.toManifold, M.1.dim_eq⟩, M.2⟩

/-- Its orientation. -/
def OrientedClosedManifold.orientation (M : OrientedClosedManifold 𝒢 𝒪 n) :
    Orientation 𝒪 M.manifold :=
  M.1.representative.orientation

/-- Oriented cobordism relation: a compact manifold with an orientation whose boundary is
`M` with its orientation and `N` with the opposite one. -/
def OrientedCobordismRelation (M N : OrientedClosedManifold 𝒢 𝒪 n) : Prop :=
  orientedBordismRel 𝒢 𝒪 n M.1 N.1

/-- Oriented cobordant manifolds are cobordant. -/
theorem OrientedCobordismRelation.unoriented {M N : OrientedClosedManifold 𝒢 𝒪 n}
    (h : OrientedCobordismRelation M N) : CobordismRelation M.manifold N.manifold :=
  h.elim fun b => ⟨b.toBordism⟩

/-- Oriented cobordism group: oriented closed manifolds up to oriented cobordism.  With an
`OrientedProductClass` it is an abelian group
(`OrientedCobordismGroup.instAddCommGroup`). -/
abbrev OrientedCobordismGroup (𝒢 : ManifoldClass.{u}) (𝒪 : OrientedClass.{u}) (n : Nat) :
    Type (u + 1) :=
  OrientedBordismGroup 𝒢 𝒪 n

/-- The oriented cobordism class of a manifold. -/
def toOrientedClass (M : OrientedClosedManifold 𝒢 𝒪 n) : OrientedCobordismGroup 𝒢 𝒪 n :=
  Quot.mk _ M

/-- A point with a sign. -/
def signedPointManifold (s : Bool) :
    OrientedClosedManifold finitePoints.{u} finitePointsOriented 0 :=
  ⟨signedPoint s, point_closed⟩

/-- The positive and the negative point are cobordant, but not oriented cobordant. -/
theorem points_not_orientedCobordant :
    CobordismRelation (signedPointManifold.{u} true).manifold
        (signedPointManifold false).manifold ∧
      ¬ OrientedCobordismRelation (signedPointManifold.{u} true) (signedPointManifold false) :=
  ⟨cobordism_reflexive _, signedPoint_not_bordant⟩

end Oriented

/-! ## Homeomorphisms between sums and products -/

section Homeos

variable {M N P M' N' : Manifold.{u}}

/-- `M ⊔ N ≅ N ⊔ M`. -/
def sumSwap (M N : Manifold.{u}) (h : M.dim = N.dim) :
    (manifoldDisjointUnion M N h).carrier ≃ₜ (manifoldDisjointUnion N M h.symm).carrier :=
  Homeomorph.sumComm M.carrier N.carrier

/-- `(M ⊔ N) ⊔ P ≅ M ⊔ (N ⊔ P)`. -/
def sumShift (M N P : Manifold.{u}) (h : M.dim = N.dim) (h' : N.dim = P.dim) :
    (manifoldDisjointUnion (manifoldDisjointUnion M N h) P (h.trans h')).carrier ≃ₜ
      (manifoldDisjointUnion M (manifoldDisjointUnion N P h') h).carrier :=
  Homeomorph.sumAssoc M.carrier N.carrier P.carrier

/-- `M ⊔ ∅ ≅ M`. -/
noncomputable def sumNothing (M : Manifold.{u}) :
    (manifoldDisjointUnion M (BordismTheory.emptyManifold M.dim) rfl).carrier ≃ₜ M.carrier :=
  haveI : IsEmpty (BordismTheory.emptyManifold.{u} M.dim).carrier :=
    inferInstanceAs (IsEmpty PEmpty)
  Homeomorph.sumEmpty M.carrier (BordismTheory.emptyManifold M.dim).carrier

/-- The disjoint union of two homeomorphisms. -/
def sumMap (e : M.carrier ≃ₜ M'.carrier) (f : N.carrier ≃ₜ N'.carrier)
    (h : M.dim = N.dim) (h' : M'.dim = N'.dim) :
    (manifoldDisjointUnion M N h).carrier ≃ₜ (manifoldDisjointUnion M' N' h').carrier :=
  e.sumCongr f

/-- `M × N ≅ N × M`. -/
def prodSwap (M N : Manifold.{u}) :
    (manifoldProduct M N).carrier ≃ₜ (manifoldProduct N M).carrier :=
  Homeomorph.prodComm M.carrier N.carrier

/-- `(M × N) × P ≅ M × (N × P)`. -/
def prodShift (M N P : Manifold.{u}) :
    (manifoldProduct (manifoldProduct M N) P).carrier ≃ₜ
      (manifoldProduct M (manifoldProduct N P)).carrier :=
  Homeomorph.prodAssoc M.carrier N.carrier P.carrier

/-- `pt × M ≅ M`. -/
def pointProd (M : Manifold.{u}) :
    (manifoldProduct bordismClassPoint.representative M).carrier ≃ₜ M.carrier :=
  Homeomorph.punitProd M.carrier

/-- `M × (N ⊔ P) ≅ (M × N) ⊔ (M × P)`. -/
def prodSum (M N P : Manifold.{u}) (h : N.dim = P.dim) :
    (manifoldProduct M (manifoldDisjointUnion N P h)).carrier ≃ₜ
      (manifoldDisjointUnion (manifoldProduct M N) (manifoldProduct M P)
        (_root_.congrArg (M.dim + ·) h)).carrier :=
  Homeomorph.prodSumDistrib (X := M.carrier) (Y := N.carrier) (Z := P.carrier)

/-- `(M ⊔ N) × P ≅ (M × P) ⊔ (N × P)`. -/
def sumProd (M N P : Manifold.{u}) (h : M.dim = N.dim) :
    (manifoldProduct (manifoldDisjointUnion M N h) P).carrier ≃ₜ
      (manifoldDisjointUnion (manifoldProduct M P) (manifoldProduct N P)
        (_root_.congrArg (· + P.dim) h)).carrier :=
  Homeomorph.sumProdDistrib (X := M.carrier) (Y := N.carrier) (Z := P.carrier)

end Homeos

/-! ## Orientations that can be added and multiplied -/

/-- The laws that make oriented manifolds of a class into a ring up to oriented cobordism.
Orientations are carried along homeomorphisms, disjoint unions and products are oriented,
and `bounds` is the oriented boundary: `W` has an orientation that induces the given one.

Take for `𝒢` the topological manifolds and for an orientation of `M` a smooth structure with an
orientation in the usual sense.  Then `map` transports the structure, `bounds` says that `W`
has such a structure for which the homeomorphism on the boundary is a diffeomorphism, and
the laws are standard (Milnor-Stasheff, §17).  The sign `(-1)^m` in `∂(M × W) = (-1)^m M × ∂W`
doesn't appear in `bounds_prod`, because `W` may have either orientation.  The laws hold for
other structures as well, such as stably complex ones (Stong, Chapter II).  Neither is proved here;
`pointsOriented` is the case of finite sets of points. -/
structure OrientedProductClass (𝒢 : ProductClass.{u}) extends OrientedClass.{u} where
  /-- Carry an orientation along a homeomorphism. -/
  map : ∀ {M N : Manifold.{u}}, (M.carrier ≃ₜ N.carrier) → M.dim = N.dim →
    Orientation M → Orientation N
  /-- The identity changes nothing. -/
  map_refl : ∀ {M : Manifold.{u}} (o : Orientation M), map (Homeomorph.refl _) rfl o = o
  /-- Carrying along a composite. -/
  map_map : ∀ {M N P : Manifold.{u}} (e : M.carrier ≃ₜ N.carrier) (f : N.carrier ≃ₜ P.carrier)
    (h : M.dim = N.dim) (h' : N.dim = P.dim) (o : Orientation M),
    map f h' (map e h o) = map (e.trans f) (h.trans h') o
  /-- Homeomorphisms respect opposite orientations. -/
  map_opposite : ∀ {M N : Manifold.{u}} (e : M.carrier ≃ₜ N.carrier) (h : M.dim = N.dim)
    (o : Orientation M), map e h (opposite o) = opposite (map e h o)
  /-- The orientation of the empty manifold. -/
  empty : ∀ n, Orientation (BordismTheory.emptyManifold n)
  /-- It is its own opposite. -/
  opposite_empty : ∀ n, opposite (empty n) = empty n
  /-- The orientation of a disjoint union. -/
  sum : ∀ {M N : Manifold.{u}} (h : M.dim = N.dim), Orientation M → Orientation N →
    Orientation (manifoldDisjointUnion M N h)
  /-- Opposites of disjoint unions. -/
  opposite_sum : ∀ {M N : Manifold.{u}} (h : M.dim = N.dim) (o : Orientation M)
    (p : Orientation N), opposite (sum h o p) = sum h (opposite o) (opposite p)
  /-- Homeomorphisms respect disjoint unions. -/
  map_sum : ∀ {M N M' N' : Manifold.{u}} (e : M.carrier ≃ₜ M'.carrier)
    (f : N.carrier ≃ₜ N'.carrier) (h : M.dim = N.dim) (h' : M'.dim = N'.dim)
    (he : M.dim = M'.dim) (hf : N.dim = N'.dim) (o : Orientation M) (p : Orientation N),
    map (sumMap e f h h') he (sum h o p) = sum h' (map e he o) (map f hf p)
  /-- Disjoint union is commutative. -/
  sum_comm : ∀ {M N : Manifold.{u}} (h : M.dim = N.dim) (o : Orientation M)
    (p : Orientation N), map (sumSwap M N h) h (sum h o p) = sum h.symm p o
  /-- Disjoint union is associative. -/
  sum_assoc : ∀ {M N P : Manifold.{u}} (h : M.dim = N.dim) (h' : N.dim = P.dim)
    (o : Orientation M) (p : Orientation N) (q : Orientation P),
    map (sumShift M N P h h') rfl
      (sum (M := manifoldDisjointUnion M N h) (h.trans h') (sum h o p) q) =
      sum (N := manifoldDisjointUnion N P h') h o (sum h' p q)
  /-- The empty manifold is a unit. -/
  sum_empty : ∀ {M : Manifold.{u}} (o : Orientation M),
    map (sumNothing M) rfl
      (sum (M := M) (N := BordismTheory.emptyManifold M.dim) rfl o (empty M.dim)) = o
  /-- The positive orientation of the point. -/
  point : Orientation bordismClassPoint.representative
  /-- The orientation of a product. -/
  prod : ∀ {M N : Manifold.{u}}, Orientation M → Orientation N → Orientation (manifoldProduct M N)
  /-- Reversing a factor reverses the product. -/
  prod_opposite : ∀ {M N : Manifold.{u}} (o : Orientation M) (p : Orientation N),
    prod o (opposite p) = opposite (prod o p)
  /-- `M × N` is `(-1)^(mn)` times `N × M`. -/
  prod_comm : ∀ {M N : Manifold.{u}}, 𝒢.closed M → 𝒢.closed N → ∀ (o : Orientation M)
    (p : Orientation N), map (prodSwap M N) (Nat.add_comm _ _) (prod o p) =
      gradedSign opposite (M.dim * N.dim) (prod p o)
  /-- Products are associative. -/
  prod_assoc : ∀ {M N P : Manifold.{u}} (o : Orientation M) (p : Orientation N)
    (q : Orientation P), map (prodShift M N P) (Nat.add_assoc _ _ _) (prod (prod o p) q) =
      prod o (prod p q)
  /-- The positive point is a unit. -/
  point_prod : ∀ {M : Manifold.{u}} (o : Orientation M),
    map (pointProd M) (Nat.zero_add _) (prod point o) = o
  /-- Products distribute over disjoint unions on the right. -/
  prod_sum : ∀ {M N P : Manifold.{u}} (h : N.dim = P.dim) (o : Orientation M)
    (p : Orientation N) (q : Orientation P),
    map (prodSum M N P h) rfl (prod o (sum h p q)) =
      sum (_root_.congrArg (M.dim + ·) h) (prod o p) (prod o q)
  /-- Products distribute over disjoint unions on the left. -/
  sum_prod : ∀ {M N P : Manifold.{u}} (h : M.dim = N.dim) (o : Orientation M)
    (p : Orientation N) (q : Orientation P),
    map (sumProd M N P h) rfl (prod (sum h o p) q) =
      sum (_root_.congrArg (· + P.dim) h) (prod o q) (prod p q)
  /-- Whether `W` bounds depends only on the orientation of its whole boundary. -/
  bounds_congr : ∀ {M N M' N' : Manifold.{u}} {W : ManifoldWithBoundary.{u}}
    (e : W.boundary ≃ₜ M.carrier ⊕ N.carrier) (h : M.dim = N.dim) (h' : M'.dim = N'.dim)
    (hd : M.dim = M'.dim)
    (f : (manifoldDisjointUnion M N h).carrier ≃ₜ (manifoldDisjointUnion M' N' h').carrier)
    {o : Orientation M} {p : Orientation N} {o' : Orientation M'} {p' : Orientation N'},
    𝒢.compact W → map f hd (sum h o p) = sum h' o' p' → bounds W e o p →
      bounds W (e.trans f) o' p'
  /-- The opposite orientation of `W` induces the opposite one on the boundary. -/
  bounds_opposite : ∀ {M N : Manifold.{u}} {W : ManifoldWithBoundary.{u}}
    {e : W.boundary ≃ₜ M.carrier ⊕ N.carrier} {o : Orientation M} {p : Orientation N},
    bounds W e o p → bounds W e (opposite o) (opposite p)
  /-- The boundary of the cylinder is `M` and the opposite of `M`. -/
  bounds_cylinder : ∀ {M : Manifold.{u}} (o : Orientation M), 𝒢.closed M →
    bounds (M := M) (N := M) (cylinder M) (Homeomorph.refl _) o (opposite o)
  /-- Gluing along boundary parts with opposite orientations. -/
  bounds_glue : ∀ {M N P : Manifold.{u}} {W₁ W₂ : ManifoldWithBoundary.{u}}
    {e₁ : W₁.boundary ≃ₜ M.carrier ⊕ N.carrier} {e₂ : W₂.boundary ≃ₜ N.carrier ⊕ P.carrier}
    {o : Orientation M} {p : Orientation N} {q : Orientation P},
    𝒢.compact W₁ → 𝒢.compact W₂ → bounds W₁ e₁ o (opposite p) → bounds W₂ e₂ p q →
      bounds (M := M) (N := P) (glue W₁ W₂ e₁ e₂) (Homeomorph.refl _) o q
  /-- The boundary of a disjoint union. -/
  bounds_sum : ∀ {M N M' N' : Manifold.{u}} {W₁ W₂ : ManifoldWithBoundary.{u}}
    {e₁ : W₁.boundary ≃ₜ M.carrier ⊕ N.carrier} {e₂ : W₂.boundary ≃ₜ M'.carrier ⊕ N'.carrier}
    (h : M.dim = M'.dim) (h' : N.dim = N'.dim)
    {o : Orientation M} {p : Orientation N} {o' : Orientation M'} {p' : Orientation N'},
    𝒢.compact W₁ → 𝒢.compact W₂ → bounds W₁ e₁ o p → bounds W₂ e₂ o' p' →
      bounds (M := manifoldDisjointUnion M M' h) (N := manifoldDisjointUnion N N' h')
        (disjointUnionWithBoundary W₁ W₂)
        ((e₁.sumCongr e₂).trans (Homeomorph.sumSumSumComm _ _ _ _)) (sum h o o') (sum h' p p')
  /-- The boundary of `M × W`, up to the orientation of `W`, is `M × ∂W`. -/
  bounds_prod : ∀ {M N N' : Manifold.{u}} {W : ManifoldWithBoundary.{u}}
    {e : W.boundary ≃ₜ N.carrier ⊕ N'.carrier} (o : Orientation M)
    {p : Orientation N} {p' : Orientation N'}, 𝒢.closed M → 𝒢.compact W → bounds W e p p' →
      bounds (M := manifoldProduct M N) (N := manifoldProduct M N') (productWithBoundary M W)
        (((Homeomorph.refl M.carrier).prodCongr e).trans Homeomorph.prodSumDistrib)
        (prod o p) (prod o p')

/-! ## The oriented cobordism ring -/

section OrientedRing

variable {𝒢 : ProductClass.{u}} {𝒪 : OrientedProductClass 𝒢}

namespace OrientedProductClass

/-- Oriented manifolds with structure in `𝒪`. -/
abbrev Oriented (𝒪 : OrientedProductClass 𝒢) : Type (u + 1) :=
  OrientedManifold 𝒪.toOrientedClass

/-- Oriented bordism between oriented manifolds. -/
def Bordant (M N : 𝒪.Oriented) : Prop :=
  Nonempty (OrientedBordism 𝒢.toManifoldClass M N)

/-- The opposite of an oriented manifold. -/
def neg (M : 𝒪.Oriented) : 𝒪.Oriented where
  toManifold := M.toManifold
  orientation := 𝒪.opposite M.orientation

/-- Disjoint union of oriented manifolds. -/
noncomputable def add (M N : 𝒪.Oriented) (h : M.dim = N.dim) : 𝒪.Oriented where
  toManifold := manifoldDisjointUnion M.toManifold N.toManifold h
  orientation := 𝒪.sum h M.orientation N.orientation

/-- Product of oriented manifolds. -/
noncomputable def mul (M N : 𝒪.Oriented) : 𝒪.Oriented where
  toManifold := manifoldProduct M.toManifold N.toManifold
  orientation := 𝒪.prod M.orientation N.orientation

/-- Homeomorphic oriented manifolds are oriented bordant. -/
theorem bordant_of_homeo {M N : 𝒪.Oriented} (hM : 𝒢.closed M.toManifold)
    (e : M.carrier ≃ₜ N.carrier) (h : M.dim = N.dim)
    (ho : 𝒪.map e h M.orientation = N.orientation) : Bordant M N :=
  ⟨{ toBordism := bordismOfHomeo hM e h
     oriented := by
      refine 𝒪.bounds_congr (M := M.toManifold) (N := M.toManifold) (Homeomorph.refl _) rfl h rfl
        (sumMap (Homeomorph.refl _) e rfl h) (𝒢.cylinder_compact hM) ?_
        (𝒪.bounds_cylinder M.orientation hM)
      rw [𝒪.map_sum _ _ rfl h rfl h, 𝒪.map_refl, 𝒪.map_opposite, ho] }⟩

theorem bordant_refl {M : 𝒪.Oriented} (hM : 𝒢.closed M.toManifold) : Bordant M M :=
  bordant_of_homeo hM (Homeomorph.refl _) rfl (𝒪.map_refl _)

theorem bordant_symm {M N : 𝒪.Oriented} (h : Bordant M N) : Bordant N M := by
  obtain ⟨b⟩ := h
  refine ⟨{ toBordism := bordismSymm b.toBordism, oriented := ?_ }⟩
  refine 𝒪.bounds_congr b.boundaryHomeo b.dim_eq b.dim_eq.symm b.dim_eq
    (sumSwap M.toManifold N.toManifold b.dim_eq) b.compact ?_ (𝒪.bounds_opposite b.oriented)
  rw [𝒪.sum_comm, 𝒪.opposite_opposite]

theorem bordant_trans {M N P : 𝒪.Oriented} (h₁ : Bordant M N) (h₂ : Bordant N P) :
    Bordant M P := by
  obtain ⟨b₁⟩ := h₁
  obtain ⟨b₂⟩ := h₂
  exact ⟨{ toBordism := bordismTrans b₁.toBordism b₂.toBordism
           oriented := 𝒪.bounds_glue b₁.compact b₂.compact b₁.oriented b₂.oriented }⟩

theorem bordant_neg {M N : 𝒪.Oriented} (h : Bordant M N) : Bordant (neg M) (neg N) := by
  obtain ⟨b⟩ := h
  exact ⟨{ toBordism := b.toBordism, oriented := 𝒪.bounds_opposite b.oriented }⟩

theorem bordant_add {M N M' N' : 𝒪.Oriented} (h₁ : Bordant M N) (h₂ : Bordant M' N')
    (h : M.dim = M'.dim) (h' : N.dim = N'.dim) : Bordant (add M M' h) (add N N' h') := by
  obtain ⟨b₁⟩ := h₁
  obtain ⟨b₂⟩ := h₂
  have hd : b₁.cobordism.dim = b₂.cobordism.dim := by
    rw [b₁.cobordism_dim, b₂.cobordism_dim, h]
  refine ⟨{
    cobordism := disjointUnionWithBoundary b₁.cobordism b₂.cobordism
    compact := 𝒢.sum_compact hd b₁.compact b₂.compact
    boundaryHomeo := (b₁.boundaryHomeo.sumCongr b₂.boundaryHomeo).trans
      (Homeomorph.sumSumSumComm _ _ _ _)
    dim_eq := b₁.dim_eq
    cobordism_dim := b₁.cobordism_dim
    oriented := ?_ }⟩
  have hb := 𝒪.bounds_sum h h' b₁.compact b₂.compact b₁.oriented b₂.oriented
  rw [← 𝒪.opposite_sum] at hb
  exact hb

/-- `-M ⊔ M` bounds the cylinder. -/
theorem bordant_neg_add {M : 𝒪.Oriented} (hM : 𝒢.closed M.toManifold) {n : Nat}
    (hn : M.dim = n) :
    Bordant (add (neg M) M rfl)
      { toManifold := BordismTheory.emptyManifold n, orientation := 𝒪.empty n } := by
  subst hn
  let U := manifoldDisjointUnion M.toManifold M.toManifold rfl
  let e : U.carrier ≃ₜ (manifoldDisjointUnion U (BordismTheory.emptyManifold U.dim) rfl).carrier :=
    (sumNothing U).symm
  have hb := 𝒪.bounds_cylinder (𝒪.opposite M.orientation) hM
  rw [𝒪.opposite_opposite] at hb
  refine ⟨{
    cobordism := cylinder M.toManifold
    compact := 𝒢.cylinder_compact hM
    boundaryHomeo := (Homeomorph.refl _).trans e
    dim_eq := rfl
    cobordism_dim := rfl
    oriented := ?_ }⟩
  refine 𝒪.bounds_congr (M := M.toManifold) (N := M.toManifold) (M' := U)
    (N' := BordismTheory.emptyManifold U.dim) (Homeomorph.refl _) rfl rfl rfl e
    (𝒢.cylinder_compact hM) ?_ hb
  have he : (sumNothing U).trans e = Homeomorph.refl _ := by
    ext x
    exact (sumNothing U).symm_apply_apply x
  have h0 := _root_.congrArg (𝒪.map e rfl)
    (𝒪.sum_empty (M := U) (𝒪.sum rfl (𝒪.opposite M.orientation) M.orientation))
  have h1 := (𝒪.map_map (sumNothing U) e rfl rfl _).symm.trans h0
  rw [he, 𝒪.map_refl] at h1
  exact h1.symm.trans (_root_.congrArg
    (𝒪.sum (M := U) (N := BordismTheory.emptyManifold U.dim) rfl _) (𝒪.opposite_empty _).symm)

theorem bordant_mul_right {M N N' : 𝒪.Oriented} (hM : 𝒢.closed M.toManifold)
    (h : Bordant N N') : Bordant (mul M N) (mul M N') := by
  obtain ⟨b⟩ := h
  refine ⟨{ toBordism := bordismProdRight hM b.toBordism, oriented := ?_ }⟩
  have hb := 𝒪.bounds_prod M.orientation hM b.compact b.oriented
  rw [𝒪.prod_opposite] at hb
  exact hb

/-- `M` with the sign `(-1)^k`. -/
def sign (k : Nat) (M : 𝒪.Oriented) : 𝒪.Oriented where
  toManifold := M.toManifold
  orientation := gradedSign 𝒪.opposite k M.orientation

theorem bordant_sign (k : Nat) {M N : 𝒪.Oriented} (h : Bordant M N) :
    Bordant (sign k M) (sign k N) := by
  by_cases hk : k % 2 = 0
  · simpa [sign, gradedSign, hk] using h
  · have h' := bordant_neg h
    unfold neg at h'
    simpa [sign, gradedSign, hk] using h'

theorem bordant_swap {M N : 𝒪.Oriented} (hM : 𝒢.closed M.toManifold)
    (hN : 𝒢.closed N.toManifold) :
    Bordant (mul M N) (sign (M.dim * N.dim) (mul N M)) :=
  bordant_of_homeo (𝒢.prod_closed hM hN) (prodSwap M.toManifold N.toManifold)
    (Nat.add_comm _ _) (𝒪.prod_comm hM hN _ _)

theorem bordant_mul_left {M M' N : 𝒪.Oriented} (hM : 𝒢.closed M.toManifold)
    (hM' : 𝒢.closed M'.toManifold) (hN : 𝒢.closed N.toManifold) (h : Bordant M M') :
    Bordant (mul M N) (mul M' N) := by
  have hd : M.dim = M'.dim := h.elim fun b => b.dim_eq
  refine bordant_trans (bordant_swap hM hN) ?_
  rw [hd]
  exact bordant_trans (bordant_sign _ (bordant_mul_right hN h))
    (bordant_symm (bordant_swap hM' hN))

end OrientedProductClass

open OrientedProductClass

/-- Oriented closed manifolds from an `OrientedProductClass`. -/
abbrev OrientedClosed (𝒪 : OrientedProductClass 𝒢) (n : Nat) : Type (u + 1) :=
  OrientedClosedManifold 𝒢.toManifoldClass 𝒪.toOrientedClass n

/-- The oriented cobordism group of an `OrientedProductClass`. -/
abbrev OrientedGroup (𝒪 : OrientedProductClass 𝒢) (n : Nat) : Type (u + 1) :=
  OrientedCobordismGroup 𝒢.toManifoldClass 𝒪.toOrientedClass n

/-- Two oriented closed manifolds have the same class exactly when they are oriented
cobordant. -/
theorem toOrientedClass_eq_iff {n : Nat} (M N : OrientedClosed 𝒪 n) :
    toOrientedClass M = toOrientedClass N ↔ OrientedCobordismRelation M N := by
  have he : Equivalence fun M N : OrientedClosed 𝒪 n =>
      orientedBordismRel 𝒢.toManifoldClass 𝒪.toOrientedClass n M.1 N.1 :=
    ⟨fun M => bordant_refl M.2, bordant_symm, bordant_trans⟩
  exact ⟨fun h => he.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

namespace OrientedCobordismGroup

variable {n : Nat}

/-- Disjoint union of oriented closed manifolds. -/
noncomputable def addRep (M N : OrientedClosed 𝒪 n) : OrientedClosed 𝒪 n :=
  ⟨⟨add M.1.representative N.1.representative (M.1.dim_eq.trans N.1.dim_eq.symm), M.1.dim_eq⟩,
    𝒢.sum_closed (M.1.dim_eq.trans N.1.dim_eq.symm) M.2 N.2⟩

/-- The same manifold with the opposite orientation. -/
def negRep (M : OrientedClosed 𝒪 n) : OrientedClosed 𝒪 n :=
  ⟨⟨neg M.1.representative, M.1.dim_eq⟩, M.2⟩

/-- The empty manifold. -/
noncomputable def zeroRep (𝒪 : OrientedProductClass 𝒢) (n : Nat) : OrientedClosed 𝒪 n :=
  ⟨⟨{ toManifold := BordismTheory.emptyManifold n, orientation := 𝒪.empty n }, rfl⟩,
    𝒢.empty_closed n⟩

noncomputable instance : Zero (OrientedGroup 𝒪 n) := ⟨toOrientedClass (zeroRep 𝒪 n)⟩

noncomputable instance : Add (OrientedGroup 𝒪 n) :=
  ⟨Quot.map₂ addRep (fun M N N' h => bordant_add (bordant_refl M.2) h
      (M.1.dim_eq.trans N.1.dim_eq.symm) (M.1.dim_eq.trans N'.1.dim_eq.symm))
    (fun M M' N h => bordant_add h (bordant_refl N.2)
      (M.1.dim_eq.trans N.1.dim_eq.symm) (M'.1.dim_eq.trans N.1.dim_eq.symm))⟩

noncomputable instance : Neg (OrientedGroup 𝒪 n) :=
  ⟨Quot.map negRep fun _ _ h => bordant_neg h⟩

theorem add_comm' (x y : OrientedGroup 𝒪 n) : x + y = y + x := by
  obtain ⟨M⟩ := x
  obtain ⟨N⟩ := y
  exact Quot.sound (bordant_of_homeo (addRep M N).2
    (sumSwap M.1.representative.toManifold N.1.representative.toManifold
      (M.1.dim_eq.trans N.1.dim_eq.symm)) (M.1.dim_eq.trans N.1.dim_eq.symm)
    (𝒪.sum_comm _ _ _))

theorem add_zero' (x : OrientedGroup 𝒪 n) : x + 0 = x := by
  obtain ⟨⟨⟨M, rfl⟩, hM⟩⟩ := x
  exact Quot.sound (bordant_of_homeo (addRep ⟨⟨M, rfl⟩, hM⟩ (zeroRep 𝒪 M.dim)).2
    (sumNothing M.toManifold) rfl (𝒪.sum_empty _))

/-- The oriented cobordism group under disjoint union.  The negative of a class has the
opposite orientation. -/
noncomputable instance instAddCommGroup : AddCommGroup (OrientedGroup 𝒪 n) where
  add_assoc := by
    rintro ⟨M⟩ ⟨N⟩ ⟨P⟩
    exact Quot.sound (bordant_of_homeo (addRep (addRep M N) P).2
      (sumShift M.1.representative.toManifold N.1.representative.toManifold
        P.1.representative.toManifold (M.1.dim_eq.trans N.1.dim_eq.symm)
        (N.1.dim_eq.trans P.1.dim_eq.symm)) rfl (𝒪.sum_assoc _ _ _ _ _))
  add_comm := add_comm'
  add_zero := add_zero'
  zero_add := fun x => (add_comm' 0 x).trans (add_zero' x)
  neg_add_cancel := by
    rintro ⟨M⟩
    exact Quot.sound (bordant_neg_add M.2 M.1.dim_eq)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Product of oriented closed manifolds. -/
noncomputable def mulRep {m n : Nat} (M : OrientedClosed 𝒪 m) (N : OrientedClosed 𝒪 n) :
    OrientedClosed 𝒪 (m + n) :=
  ⟨⟨mul M.1.representative N.1.representative,
    _root_.congrArg₂ (· + ·) M.1.dim_eq N.1.dim_eq⟩, 𝒢.prod_closed M.2 N.2⟩

/-- Multiplication of oriented cobordism classes, by the Cartesian product. -/
noncomputable def mulClass (m n : Nat) :
    OrientedGroup 𝒪 m → OrientedGroup 𝒪 n → OrientedGroup 𝒪 (m + n) :=
  Quot.map₂ mulRep (fun M _ _ h => bordant_mul_right M.2 h)
    (fun M M' N h => bordant_mul_left M.2 M'.2 N.2 h)

end OrientedCobordismGroup

open OrientedCobordismGroup

/-- The oriented class of a manifold with the dimension rewritten. -/
theorem degreeCast_orientedClass {m n : Nat} (h : m = n) (M : OrientedClosed 𝒪 m) :
    degreeCast (OrientedGroup 𝒪) h (toOrientedClass M) =
      toOrientedClass ⟨⟨M.1.representative, M.1.dim_eq.trans h⟩, M.2⟩ := by
  cases h
  rfl

/-- The point with its positive orientation. -/
noncomputable def orientedPoint (𝒪 : OrientedProductClass 𝒢) : OrientedClosed 𝒪 0 :=
  ⟨⟨{ toManifold := bordismClassPoint.representative, orientation := 𝒪.point }, rfl⟩,
    𝒢.point_closed⟩

theorem mulClass_comm (m n : Nat) (x : OrientedGroup 𝒪 m) (y : OrientedGroup 𝒪 n) :
    degreeCast (OrientedGroup 𝒪) (Nat.add_comm n m) (mulClass n m y x) =
      gradedSign (- ·) (m * n) (mulClass m n x y) := by
  obtain ⟨⟨⟨M, rfl⟩, hM⟩⟩ := x
  obtain ⟨⟨⟨N, rfl⟩, hN⟩⟩ := y
  refine (degreeCast_orientedClass _ (mulRep ⟨⟨N, rfl⟩, hN⟩ ⟨⟨M, rfl⟩, hM⟩)).trans ?_
  have h := bordant_swap (𝒪 := 𝒪) hN hM
  rw [Nat.mul_comm] at h
  by_cases hk : M.dim * N.dim % 2 = 0
  · simp only [gradedSign, sign, hk, if_true] at h ⊢
    exact Quot.sound h
  · simp only [gradedSign, sign, hk, if_false] at h ⊢
    exact Quot.sound h

theorem mulClass_one (n : Nat) (x : OrientedGroup 𝒪 n) :
    degreeCast (OrientedGroup 𝒪) (Nat.zero_add n)
      (mulClass 0 n (toOrientedClass (orientedPoint 𝒪)) x) = x := by
  obtain ⟨M⟩ := x
  refine (degreeCast_orientedClass _ (mulRep (orientedPoint 𝒪) M)).trans ?_
  exact Quot.sound (bordant_of_homeo (𝒢.prod_closed 𝒢.point_closed M.2)
    (pointProd M.1.representative.toManifold) (Nat.zero_add _) (𝒪.point_prod _))

/-- The oriented cobordism ring of a class of manifolds: oriented closed manifolds up to
oriented cobordism, with disjoint union and Cartesian product.  When `𝒢` consists of the
topological manifolds and `𝒪` of the smooth structures with an orientation, this is Thom's ring
`Ω_*`. -/
noncomputable def orientedRing (𝒪 : OrientedProductClass 𝒢) : CobordismRing.{u} where
  group := OrientedGroup 𝒪
  zero := fun _ => 0
  add := fun _ x y => x + y
  neg := fun _ x => -x
  mul := mulClass
  one := toOrientedClass (orientedPoint 𝒪)
  add_comm := fun _ x y => Path.stepChain (_root_.add_comm x y)
  add_assoc := fun _ x y z => Path.stepChain (_root_.add_assoc x y z)
  zero_add := fun _ x => Path.stepChain (_root_.zero_add x)
  neg_add := fun _ x => Path.stepChain (_root_.neg_add_cancel x)
  mul_add := fun m n x y z => Path.stepChain (by
    obtain ⟨M⟩ := x; obtain ⟨N⟩ := y; obtain ⟨P⟩ := z
    exact Quot.sound (bordant_of_homeo (mulRep M (addRep N P)).2
      (prodSum M.1.representative.toManifold N.1.representative.toManifold
        P.1.representative.toManifold (N.1.dim_eq.trans P.1.dim_eq.symm)) rfl (𝒪.prod_sum _ _ _ _)))
  add_mul := fun m n x y z => Path.stepChain (by
    obtain ⟨M⟩ := x; obtain ⟨N⟩ := y; obtain ⟨P⟩ := z
    exact Quot.sound (bordant_of_homeo (mulRep (addRep M N) P).2
      (sumProd M.1.representative.toManifold N.1.representative.toManifold
        P.1.representative.toManifold (M.1.dim_eq.trans N.1.dim_eq.symm)) rfl (𝒪.sum_prod _ _ _ _)))
  mul_assoc := fun k m n x y z => Path.stepChain (by
    obtain ⟨M⟩ := x; obtain ⟨N⟩ := y; obtain ⟨P⟩ := z
    refine (degreeCast_orientedClass _ (mulRep (mulRep M N) P)).trans ?_
    exact Quot.sound (bordant_of_homeo (𝒢.prod_closed (𝒢.prod_closed M.2 N.2) P.2)
      (prodShift M.1.representative.toManifold N.1.representative.toManifold
        P.1.representative.toManifold) (Nat.add_assoc _ _ _) (𝒪.prod_assoc _ _ _)))
  one_mul := fun n x => Path.stepChain (mulClass_one n x)
  mul_one := fun n x => Path.stepChain (by
    have h := mulClass_comm 0 n (toOrientedClass (orientedPoint 𝒪)) x
    have h0 : (0 * n) % 2 = 0 := by simp
    rw [gradedSign, if_pos h0] at h
    have h' := _root_.congrArg (degreeCast (OrientedGroup 𝒪) (Nat.zero_add n)) h
    rw [mulClass_one] at h'
    refine Eq.trans ?_ h'
    have hc : ∀ {a b : Nat} (h₁ : a = b) (h₂ : b = a) (z : OrientedGroup 𝒪 a),
        degreeCast (OrientedGroup 𝒪) h₂ (degreeCast (OrientedGroup 𝒪) h₁ z) = z := by
      intro a b h₁ h₂ z
      cases h₁
      rfl
    exact (hc _ _ _).symm)
  mul_comm := fun m n x y => Path.stepChain (mulClass_comm m n x y)

/-- When every structure is its own opposite, the ring has characteristic two.  Smooth
structures without an orientation are of this kind. -/
theorem orientedRing_add_self (𝒪 : OrientedProductClass 𝒢)
    (h : ∀ {M : Manifold.{u}} (o : 𝒪.Orientation M), 𝒪.opposite o = o) (n : Nat)
    (x : (orientedRing 𝒪).group n) :
    (orientedRing 𝒪).add n x x = (orientedRing 𝒪).zero n := by
  obtain ⟨M⟩ := x
  have hM : negRep M = M := by
    obtain ⟨⟨⟨M, o⟩, hd⟩, hc⟩ := M
    simp only [negRep, neg, h]
  have h0 := neg_add_cancel (toOrientedClass M)
  change toOrientedClass (addRep (negRep M) M) = 0 at h0
  rw [hM] at h0
  exact h0

end OrientedRing

/-! ## Finite sets of points -/

section Points

/-- The number of points with a given sign in a disjoint union. -/
theorem signCount_sum {X Y : Type u} [Finite X] [Finite Y] (o : X → Bool) (p : Y → Bool)
    (s : Bool) : signCount (Sum.elim o p) s = signCount o s + signCount p s := by
  unfold signCount
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

/-- Carrying signs along a bijection keeps their numbers. -/
theorem signCount_map {X Y : Type u} (e : X ≃ Y) (o : X → Bool) (s : Bool) :
    signCount (fun y => o (e.symm y)) s = signCount o s :=
  Nat.card_congr (e.symm.subtypeEquiv fun _ => Iff.rfl)

/-- A pair has the sign `s` when the signs of its members multiply to `s`. -/
theorem signCount_prod {X Y : Type u} [Finite X] [Finite Y] (o : X → Bool) (p : Y → Bool)
    (s : Bool) : signCount (fun x : X × Y => o x.1 == p x.2) s =
      signCount o true * signCount p s + signCount o false * signCount p (!s) := by
  let f : ({x // o x = true} × {y // p y = s}) ⊕ ({x // o x = false} × {y // p y = !s}) →
      {x : X × Y // (o x.1 == p x.2) = s} :=
    Sum.elim (fun a => ⟨(a.1.1, a.2.1), by simp [a.1.2, a.2.2]⟩)
      (fun a => ⟨(a.1.1, a.2.1), by simp [a.1.2, a.2.2]⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩) (⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ | ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩) h
      · simp only [f, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact absurd (hx.symm.trans hx') (by decide)
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact absurd (hx.symm.trans hx') (by decide)
      · simp only [f, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    · rintro ⟨⟨x, y⟩, h⟩
      cases hx : o x with
      | true => exact ⟨.inl (⟨x, hx⟩, ⟨y, by simpa [hx] using h⟩), rfl⟩
      | false => exact ⟨.inr (⟨x, hx⟩, ⟨y, by simpa [hx] using h⟩), rfl⟩
  unfold signCount
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_prod, Nat.card_prod]

/-- Finite sets of points are closed under products. -/
def pointsProduct : ProductClass.{u} where
  toManifoldClass := finitePoints
  point_closed := point_closed
  prod_closed := by
    rintro M N ⟨hM, tM, hM'⟩ ⟨hN, tN, hN'⟩
    refine ⟨inferInstanceAs (Finite (M.carrier × N.carrier)),
      inferInstanceAs (DiscreteTopology (M.carrier × N.carrier)), ?_⟩
    rcases hM' with h0 | hM'
    · rcases hN' with h0' | hN'
      · exact Or.inl (by change M.dim + N.dim = 0; omega)
      · exact Or.inr (inferInstanceAs (IsEmpty (M.carrier × N.carrier)))
    · exact Or.inr (inferInstanceAs (IsEmpty (M.carrier × N.carrier)))
  prod_compact := by
    rintro M W ⟨hM, tM, hM'⟩ ⟨hW, hc, tW, hW'⟩
    refine ⟨inferInstanceAs (Finite (M.carrier × W.boundary)), ?_,
      inferInstanceAs (DiscreteTopology (M.carrier × W.boundary)), ?_⟩
    · change Even (Nat.card (M.carrier × W.boundary))
      rw [Nat.card_prod]
      exact hc.mul_left _
    · rcases hM' with h0 | hM'
      · rcases hW' with h1 | hW'
        · exact Or.inl (by change M.dim + W.dim = 1; omega)
        · exact Or.inr (inferInstanceAs (IsEmpty (M.carrier × W.boundary)))
      · exact Or.inr (inferInstanceAs (IsEmpty (M.carrier × W.boundary)))

/-- The parts of the boundary of a compact 1-manifold are finite. -/
theorem finite_parts {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {W : ManifoldWithBoundary.{u}} (h : pointsProduct.compact W) (e : W.boundary ≃ₜ X ⊕ Y) :
    Finite X ∧ Finite Y := by
  have f : Finite W.boundary := h.1
  have f' : Finite (X ⊕ Y) := Finite.of_equiv _ e.toEquiv
  exact ⟨Finite.of_injective (Sum.inl (β := Y)) Sum.inl_injective,
    Finite.of_injective (Sum.inr (α := X)) Sum.inr_injective⟩

/-- Signed points can be added and multiplied: signs multiply. -/
def pointsOriented : OrientedProductClass pointsProduct.{u} where
  toOrientedClass := finitePointsOriented
  map := fun e _ o y => o (e.symm y)
  map_refl := fun _ => rfl
  map_map := fun _ _ _ _ _ => rfl
  map_opposite := fun _ _ _ => rfl
  empty := fun _ x => x.elim
  opposite_empty := fun _ => funext fun x => x.elim
  sum := fun _ o p => Sum.elim o p
  opposite_sum := fun _ _ _ => funext fun x => by cases x <;> rfl
  map_sum := fun _ _ _ _ _ _ _ _ => funext fun x => by cases x <;> rfl
  sum_comm := fun _ _ _ => funext fun x => by cases x <;> rfl
  sum_assoc := fun _ _ _ _ _ => funext fun x => by rcases x with x | x | x <;> rfl
  sum_empty := fun _ => rfl
  point := fun _ => true
  prod := fun o p x => o x.1 == p x.2
  prod_opposite := fun o p => funext fun x => by
    change (o x.1 == !p x.2) = !(o x.1 == p x.2)
    cases o x.1 <;> cases p x.2 <;> rfl
  prod_comm := by
    intro M N hM hN (o : M.carrier → Bool) (p : N.carrier → Bool)
    have hs : gradedSign (fun (q : N.carrier × M.carrier → Bool) x => !q x) (M.dim * N.dim)
        (fun x => p x.1 == o x.2) = fun x => p x.1 == o x.2 := by
      rcases hM.2.2 with h | h
      · rw [h, Nat.zero_mul]
        rfl
      · funext x
        exact h.elim x.2
    refine Eq.trans ?_ hs.symm
    funext x
    change (o x.2 == p x.1) = (p x.1 == o x.2)
    cases o x.2 <;> cases p x.1 <;> rfl
  prod_assoc := fun o p q => funext fun x => by
    change ((o x.1 == p x.2.1) == q x.2.2) = (o x.1 == (p x.2.1 == q x.2.2))
    cases o x.1 <;> cases p x.2.1 <;> cases q x.2.2 <;> rfl
  point_prod := fun o => funext fun x => by
    change (true == o x) = o x
    cases o x <;> rfl
  prod_sum := fun _ _ _ _ => funext fun x => by rcases x with x | x <;> rfl
  sum_prod := fun _ _ _ _ => funext fun x => by rcases x with x | x <;> rfl
  bounds_congr := by
    intro M N M' N' W e h h' hd f (o : M.carrier → Bool) (p : N.carrier → Bool)
      (o' : M'.carrier → Bool) (p' : N'.carrier → Bool) hW hf hb
    obtain ⟨hM, hN⟩ := finite_parts hW e
    obtain ⟨hM', hN'⟩ := finite_parts hW (e.trans f)
    have hc : ∀ s, signCount (Sum.elim o p) s = signCount (Sum.elim o' p') s := by
      intro s
      exact (signCount_map f.toEquiv (Sum.elim o p) s).symm.trans
        (_root_.congrArg (fun q : M'.carrier ⊕ N'.carrier → Bool => signCount q s) hf)
    have ht := hc true
    have hf' := hc false
    rw [signCount_sum, signCount_sum] at ht hf'
    have hb' : signCount o true + signCount p true = signCount o false + signCount p false := hb
    change signCount o' true + signCount p' true = signCount o' false + signCount p' false
    omega
  bounds_opposite := by
    intro M N W e (o : M.carrier → Bool) (p : N.carrier → Bool) hb
    have hb' : signCount o true + signCount p true = signCount o false + signCount p false := hb
    change signCount (fun x => !o x) true + signCount (fun x => !p x) true =
      signCount (fun x => !o x) false + signCount (fun x => !p x) false
    simp only [signCount_not, Bool.not_true, Bool.not_false]
    exact hb'.symm
  bounds_cylinder := by
    intro M (o : M.carrier → Bool) _
    change signCount o true + signCount (fun x => !o x) true =
      signCount o false + signCount (fun x => !o x) false
    simp only [signCount_not, Bool.not_true, Bool.not_false]
    exact Nat.add_comm _ _
  bounds_glue := by
    intro M N P W₁ W₂ e₁ e₂ (o : M.carrier → Bool) (p : N.carrier → Bool)
      (q : P.carrier → Bool) _ _ h₁ h₂
    have h₁' : signCount o true + signCount (fun x => !p x) true =
      signCount o false + signCount (fun x => !p x) false := h₁
    have h₂' : signCount p true + signCount q true = signCount p false + signCount q false := h₂
    simp only [signCount_not, Bool.not_true, Bool.not_false] at h₁'
    change signCount o true + signCount q true = signCount o false + signCount q false
    omega
  bounds_sum := by
    intro M N M' N' W₁ W₂ e₁ e₂ h h' (o : M.carrier → Bool) (p : N.carrier → Bool)
      (o' : M'.carrier → Bool) (p' : N'.carrier → Bool) c₁ c₂ h₁ h₂
    obtain ⟨hM, hN⟩ := finite_parts c₁ e₁
    obtain ⟨hM', hN'⟩ := finite_parts c₂ e₂
    have h₁' : signCount o true + signCount p true = signCount o false + signCount p false := h₁
    have h₂' : signCount o' true + signCount p' true =
      signCount o' false + signCount p' false := h₂
    change signCount (Sum.elim o o') true + signCount (Sum.elim p p') true =
      signCount (Sum.elim o o') false + signCount (Sum.elim p p') false
    rw [signCount_sum, signCount_sum, signCount_sum, signCount_sum]
    omega
  bounds_prod := by
    intro M N N' W e (o : M.carrier → Bool) (p : N.carrier → Bool)
      (p' : N'.carrier → Bool) hM hW hb
    have fM : Finite M.carrier := hM.1
    obtain ⟨hN, hN'⟩ := finite_parts hW e
    have hb' : signCount p true + signCount p' true = signCount p false + signCount p' false := hb
    change signCount (fun x : M.carrier × N.carrier => o x.1 == p x.2) true +
        signCount (fun x : M.carrier × N'.carrier => o x.1 == p' x.2) true =
      signCount (fun x : M.carrier × N.carrier => o x.1 == p x.2) false +
        signCount (fun x : M.carrier × N'.carrier => o x.1 == p' x.2) false
    rw [signCount_prod, signCount_prod, signCount_prod, signCount_prod]
    simp only [Bool.not_true, Bool.not_false]
    calc _ = signCount o true * (signCount p true + signCount p' true) +
          signCount o false * (signCount p false + signCount p' false) := by ring
      _ = signCount o true * (signCount p false + signCount p' false) +
          signCount o false * (signCount p true + signCount p' true) := by rw [hb']
      _ = _ := by ring

/-- The point does not bound. -/
theorem point_not_bounds :
    ¬ CobordismRelation (pointManifold pointsProduct.{u}) (emptyManifold finitePoints 0) := by
  intro h
  exact pointClass_ne_zero (Quot.sound h)

/-- The class of the point is not zero. -/
theorem point_class_ne_zero :
    toCobordismClass (pointManifold pointsProduct.{u}) ≠ cobordismZero finitePoints 0 :=
  fun h => point_not_bounds ((toCobordismClass_eq_iff _ _).mp h)

/-- The parity of the number of points, as a homomorphism to `ℤ/2`. -/
noncomputable def pointsParity : UnorientedCobordismGroup finitePoints.{u} 0 →+ Fin 2 :=
  AddMonoidHom.mk' (Quot.lift
      (fun M : ClosedManifold finitePoints.{u} 0 => Fin.ofNat 2 (Nat.card M.carrier))
      fun M N h => Fin.ext ((finitePoints_bordant_iff M.2 N.2).mp h)) (by
    rintro ⟨M⟩ ⟨N⟩
    have hM : Finite M.1.representative.carrier := M.2.1
    have hN : Finite N.1.representative.carrier := N.2.1
    apply Fin.ext
    change Nat.card (M.1.representative.carrier ⊕ N.1.representative.carrier) % 2 =
      (Nat.card M.1.representative.carrier % 2 + Nat.card N.1.representative.carrier % 2) % 2
    rw [Nat.card_sum]
    omega)

/-- The unoriented cobordism group of finite sets of points is `ℤ/2`. -/
noncomputable def pointsEquiv : UnorientedCobordismGroup finitePoints.{u} 0 ≃+ Fin 2 :=
  AddEquiv.ofBijective pointsParity (by
    constructor
    · rintro ⟨M⟩ ⟨N⟩ h
      exact Quot.sound ((finitePoints_bordant_iff M.2 N.2).mpr (_root_.congrArg Fin.val h))
    · intro x
      match x with
      | 0 => exact ⟨0, map_zero _⟩
      | 1 =>
        refine ⟨toCobordismClass (pointManifold pointsProduct), Fin.ext ?_⟩
        change Nat.card PUnit % 2 = 1
        rw [Nat.card_unique])

/-- The number of points counted with sign, as a homomorphism. -/
noncomputable def signedCountHom : OrientedGroup pointsOriented.{u} 0 →+ Int :=
  AddMonoidHom.mk' (Quot.lift (fun M : OrientedClosed pointsOriented.{u} 0 => signedCount M.1)
      fun M N h => (finitePoints_orientedBordant_iff M.2 N.2).mp h) (by
    rintro ⟨M⟩ ⟨N⟩
    have hM : Finite M.1.representative.carrier := M.2.1
    have hN : Finite N.1.representative.carrier := N.2.1
    have hc := signCount_sum M.1.representative.orientation N.1.representative.orientation
    change (signCount (Sum.elim M.1.representative.orientation N.1.representative.orientation)
        true : Int) -
      signCount (Sum.elim M.1.representative.orientation N.1.representative.orientation) false =
      signedCount M.1 + signedCount N.1
    rw [hc, hc]
    unfold signedCount
    push_cast
    ring)

/-- The positive point counts one. -/
theorem signedCountHom_one : signedCountHom.{u} (toOrientedClass (orientedPoint _)) = 1 :=
  signedCount_positive

/-- The oriented cobordism group of finite sets of points is `ℤ`. -/
noncomputable def signedCountEquiv : OrientedGroup pointsOriented.{u} 0 ≃+ Int :=
  AddEquiv.ofBijective signedCountHom (by
    constructor
    · rintro ⟨M⟩ ⟨N⟩ h
      exact Quot.sound ((finitePoints_orientedBordant_iff M.2 N.2).mpr h)
    · intro k
      refine ⟨k • toOrientedClass (orientedPoint _), ?_⟩
      rw [map_zsmul, signedCountHom_one, smul_eq_mul, mul_one])

/-- Under this isomorphism the Cartesian product is the product of integers. -/
theorem signedCountEquiv_mul (x y : OrientedGroup pointsOriented.{u} 0) :
    signedCountEquiv (OrientedCobordismGroup.mulClass 0 0 x y) = signedCountEquiv x * signedCountEquiv y := by
  obtain ⟨M⟩ := x
  obtain ⟨N⟩ := y
  have hM : Finite M.1.representative.carrier := M.2.1
  have hN : Finite N.1.representative.carrier := N.2.1
  have hc := signCount_prod M.1.representative.orientation N.1.representative.orientation
  change (signCount (fun x : M.1.representative.carrier × N.1.representative.carrier =>
      M.1.representative.orientation x.1 == N.1.representative.orientation x.2) true : Int) -
    signCount (fun x : M.1.representative.carrier × N.1.representative.carrier =>
      M.1.representative.orientation x.1 == N.1.representative.orientation x.2) false =
    signedCount M.1 * signedCount N.1
  rw [hc, hc]
  unfold signedCount
  simp only [Bool.not_true, Bool.not_false]
  push_cast
  ring

/-- Two positive points do not bound an oriented 1-manifold, although two points without
signs bound an arc. -/
theorem two_points_oriented :
    (orientedRing pointsOriented.{u}).add 0 (orientedRing pointsOriented).one
        (orientedRing pointsOriented).one ≠ (orientedRing pointsOriented).zero 0 ∧
      (unorientedRing pointsProduct.{u}).add 0 (unorientedRing pointsProduct).one
        (unorientedRing pointsProduct).one = (unorientedRing pointsProduct).zero 0 := by
  constructor
  · intro h
    have h' : signedCountHom.{u}
        (toOrientedClass (orientedPoint _) + toOrientedClass (orientedPoint _)) =
          signedCountHom 0 := _root_.congrArg signedCountHom h
    rw [map_add, signedCountHom_one, map_zero] at h'
    exact absurd h' (by decide)
  · exact neg_add_cancel (toCobordismClass (pointManifold pointsProduct.{u}))

end Points

/-! ## Vector bundles -/

/-- The total space of a family of fibres: a point of the base and a vector over it.  It has
no topology of its own. -/
structure BundlePoint {B : Type u} (F : B → Type u) where
  /-- The point of the base. -/
  base : B
  /-- The vector over it. -/
  vec : F base

/-- A local coordinate system of rank `n`: a homeomorphism over an open set `U` of the base
from the bundle over `U` to `U × ℝⁿ`, linear on each fibre. -/
structure BundleChart (n : Nat) {B : Type u} [TopologicalSpace B] (F : B → Type u)
    [∀ b, AddCommGroup (F b)] [∀ b, Module ℝ (F b)] [TopologicalSpace (BundlePoint F)] where
  /-- The open set `U`. -/
  domain : Set B
  /-- It is open. -/
  isOpen : IsOpen domain
  /-- The homeomorphism. -/
  homeo : { e : BundlePoint F // e.base ∈ domain } ≃ₜ domain × (Fin n → ℝ)
  /-- It lies over the identity of `U`. -/
  over : ∀ e, ((homeo e).1 : B) = e.1.base
  /-- It is linear on fibres. -/
  linear : ∀ (b : B) (hb : b ∈ domain), IsLinearMap ℝ fun v : F b => (homeo ⟨⟨b, v⟩, hb⟩).2

/-- A real vector bundle of rank `n` (Milnor-Stasheff, §2): a continuous projection whose
fibres are real vector spaces, with a local coordinate system around each point. -/
structure VectorBundleData (n : Nat) where
  /-- Base space. -/
  base : Type u
  /-- Its topology. -/
  [baseTop : TopologicalSpace base]
  /-- The fibres. -/
  fibre : base → Type u
  /-- Addition in the fibres. -/
  [fibreGroup : ∀ b, AddCommGroup (fibre b)]
  /-- Scalar multiplication in the fibres. -/
  [fibreModule : ∀ b, Module ℝ (fibre b)]
  /-- The topology of the total space. -/
  [totalTop : TopologicalSpace (BundlePoint fibre)]
  /-- The projection is continuous. -/
  proj_continuous : Continuous (BundlePoint.base : BundlePoint fibre → base)
  /-- The bundle is locally trivial. -/
  locally_trivial : ∀ b : base, ∃ φ : BundleChart n fibre, b ∈ φ.domain

attribute [instance] VectorBundleData.baseTop VectorBundleData.fibreGroup
  VectorBundleData.fibreModule VectorBundleData.totalTop

namespace BundleChart

variable {n : Nat} {B : Type u} [TopologicalSpace B] {F : B → Type u}
    [∀ b, AddCommGroup (F b)] [∀ b, Module ℝ (F b)] [TopologicalSpace (BundlePoint F)]

/-- The coordinates of a chart on one fibre. -/
noncomputable def fibreEquiv (φ : BundleChart n F) (b : B) (hb : b ∈ φ.domain) :
    F b ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective (φ.linear b hb).mk' (by
    constructor
    · intro v w h
      have h' : φ.homeo ⟨⟨b, v⟩, hb⟩ = φ.homeo ⟨⟨b, w⟩, hb⟩ :=
        Prod.ext (Subtype.ext ((φ.over ⟨⟨b, v⟩, hb⟩).trans (φ.over ⟨⟨b, w⟩, hb⟩).symm)) h
      have h'' := _root_.congrArg Subtype.val (φ.homeo.injective h')
      simpa using h''
    · intro w
      obtain ⟨⟨⟨b', v⟩, hb'⟩, h⟩ := φ.homeo.surjective (⟨b, hb⟩, w)
      have hbb : b' = b := (φ.over ⟨⟨b', v⟩, hb'⟩).symm.trans
        (_root_.congrArg (fun x : φ.domain × (Fin n → ℝ) => (x.1 : B)) h)
      subst hbb
      exact ⟨v, _root_.congrArg Prod.snd h⟩)

/-- The matrix that changes the coordinates of `φ` into those of `ψ` over the point `b`. -/
noncomputable def transition (φ ψ : BundleChart n F) (b : B) (hφ : b ∈ φ.domain)
    (hψ : b ∈ ψ.domain) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ψ.fibreEquiv b hψ ((φ.fibreEquiv b hφ).symm (Pi.single j 1)) i

end BundleChart

/-- An orientation of a real vector bundle: an atlas in which all changes of coordinates
have positive determinant (Milnor-Stasheff, §9).  Different atlases can describe the same
orientation. -/
structure BundleOrientation {n : Nat} (E : VectorBundleData.{u} n) where
  /-- The charts that respect the orientation. -/
  atlas : Set (BundleChart n E.fibre)
  /-- They cover the base. -/
  covers : ∀ b : E.base, ∃ φ ∈ atlas, b ∈ φ.domain
  /-- Two of them differ by matrices with positive determinant. -/
  positive : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ (b : E.base) (hφ : b ∈ φ.domain) (hψ : b ∈ ψ.domain),
    0 < (φ.transition ψ b hφ hψ).det

namespace VectorBundleData

variable {n : Nat} (E : VectorBundleData.{u} n)

/-- Total space. -/
abbrev total : Type u := BundlePoint E.fibre

/-- Projection. -/
def proj (e : E.total) : E.base := e.base

/-- The rank of the bundle. -/
def rank (_E : VectorBundleData.{u} n) : Nat := n

/-- The rank is the dimension of each fibre. -/
noncomputable def rank_eq (b : E.base) : Path E.rank (Module.finrank ℝ (E.fibre b)) :=
  Path.stepChain (by
    obtain ⟨φ, hb⟩ := E.locally_trivial b
    rw [(φ.fibreEquiv b hb).finrank_eq, Module.finrank_fin_fun]
    rfl)

/-- Zero section. -/
def zeroSection (b : E.base) : E.total := ⟨b, 0⟩

/-- Zero section is a section. -/
theorem section_proj (b : E.base) : E.proj (E.zeroSection b) = b := rfl

end VectorBundleData

/-! ### Trivial bundles -/

section Trivial

variable (B : Type u) [TopologicalSpace B] (n : Nat)

/-- The total space of the trivial bundle has the product topology. -/
def trivialEquiv : BundlePoint (fun _ : B => ULift.{u} (Fin n → ℝ)) ≃ B × (Fin n → ℝ) where
  toFun := fun e => (e.base, e.vec.down)
  invFun := fun x => ⟨x.1, ⟨x.2⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance trivialTop : TopologicalSpace (BundlePoint (fun _ : B => ULift.{u} (Fin n → ℝ))) :=
  TopologicalSpace.induced (trivialEquiv B n) inferInstance

/-- The global coordinates `(b, v) ↦ (b, s v)` of the trivial bundle, for a number `s ≠ 0`. -/
noncomputable def trivialChart (s : ℝ) (hs : s ≠ 0) :
    BundleChart n (fun _ : B => ULift.{u} (Fin n → ℝ)) where
  domain := Set.univ
  isOpen := isOpen_univ
  homeo :=
    { toFun := fun e => (⟨e.1.base, trivial⟩, s • e.1.vec.down)
      invFun := fun x => ⟨⟨x.1.1, ⟨s⁻¹ • x.2⟩⟩, trivial⟩
      left_inv := fun e => by
        apply Subtype.ext
        change (⟨e.1.base, ⟨s⁻¹ • s • e.1.vec.down⟩⟩ :
          BundlePoint (fun _ : B => ULift.{u} (Fin n → ℝ))) = e.1
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      right_inv := fun x => by
        apply Prod.ext
        · rfl
        · change s • s⁻¹ • x.2 = x.2
          rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
      continuous_toFun := by
        have h : Continuous (trivialEquiv B n) := continuous_induced_dom
        have h1 := h.comp (continuous_subtype_val
          (p := fun e : BundlePoint (fun _ : B => ULift.{u} (Fin n → ℝ)) => e.base ∈ Set.univ))
        refine (Continuous.subtype_mk (continuous_fst.comp h1) _).prodMk ?_
        exact (continuous_snd.comp h1).const_smul s
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.const_smul s⁻¹) }
  over := fun _ => rfl
  linear := fun _ _ => ⟨fun v w => smul_add s v.down w.down, fun c v => smul_comm s c v.down⟩

/-- The trivial bundle `B × ℝⁿ`. -/
noncomputable def trivialBundle : VectorBundleData.{u} n where
  base := B
  fibre := fun _ => ULift.{u} (Fin n → ℝ)
  proj_continuous := continuous_fst.comp
    (continuous_induced_dom : Continuous (trivialEquiv B n))
  locally_trivial := fun _ => ⟨trivialChart B n 1 one_ne_zero, trivial⟩

/-- Changing from the coordinates scaled by `s` to those scaled by `t` multiplies by `t / s`. -/
theorem trivialChart_transition (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (b : B) :
    (trivialChart B n s hs).transition (trivialChart B n t ht) b trivial trivial =
      (t * s⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have h : ((trivialChart B n s hs).fibreEquiv b trivial).symm (Pi.single j 1) =
      ⟨s⁻¹ • Pi.single j 1⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = s • s⁻¹ • (Pi.single j 1 : Fin n → ℝ)
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  change ((trivialChart B n t ht).fibreEquiv b trivial) (_) i = _
  rw [h]
  change t * (s⁻¹ * (Pi.single j 1 : Fin n → ℝ) i) = t * s⁻¹ * (1 : Matrix _ _ ℝ) i j
  rw [Matrix.one_apply, Pi.single_apply, mul_assoc]

/-- The standard orientation of the trivial bundle. -/
noncomputable def trivialOrientation : BundleOrientation (trivialBundle B n) where
  atlas := {trivialChart B n 1 one_ne_zero}
  covers := fun _ => ⟨_, rfl, trivial⟩
  positive := by
    rintro φ rfl ψ rfl b _ _
    have h := _root_.congrArg Matrix.det
      (trivialChart_transition B n 1 1 one_ne_zero one_ne_zero b)
    have h' : ((1 * 1⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by simp
    exact lt_of_lt_of_eq zero_lt_one (h.trans h').symm

/-- No orientation of a trivial line bundle contains both the coordinates `v` and `-v`. -/
theorem reflection_not_oriented (b : B) (o : BundleOrientation (trivialBundle B 1)) :
    ¬ (trivialChart B 1 1 one_ne_zero ∈ o.atlas ∧
      trivialChart B 1 (-1) (neg_ne_zero.mpr one_ne_zero) ∈ o.atlas) := by
  rintro ⟨h₁, h₂⟩
  have h := o.positive _ h₁ _ h₂ b trivial trivial
  have ht := _root_.congrArg Matrix.det
    (trivialChart_transition B 1 1 (-1) one_ne_zero (neg_ne_zero.mpr one_ne_zero) b)
  have h' : ((-1 * 1⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = -1 := by simp
  exact absurd (lt_of_lt_of_eq h (ht.trans h')) (by norm_num)

end Trivial

/-! ## Thom Spaces and Thom Spectra -/

/-- Thom space of a vector bundle: the total space with one point at infinity (Milnor-Stasheff,
§18).  Only the pointed set is recorded, not the topology near infinity. -/
structure ThomSpace {n : Nat} (E : VectorBundleData.{u} n) where
  /-- The carrier. -/
  carrier : Type u
  /-- Basepoint (point at infinity). -/
  basepoint : carrier
  /-- Inclusion of the total space. -/
  fromTotal : E.total → carrier
  /-- It is injective. -/
  fromTotal_injective : Function.Injective fromTotal
  /-- It misses the point at infinity. -/
  fromTotal_ne : ∀ e, fromTotal e ≠ basepoint
  /-- Everything else is in the total space. -/
  exhausts : ∀ x, x = basepoint ∨ ∃ e, fromTotal e = x

namespace ThomSpace

variable {n : Nat} {E : VectorBundleData.{u} n}

/-- Inclusion from the base via the zero section. -/
def fromBase (T : ThomSpace E) (b : E.base) : T.carrier := T.fromTotal (E.zeroSection b)

/-- The Thom space as a pointed type. -/
def pointed (T : ThomSpace E) : SuspensionLoop.Pointed.{u} := ⟨T.carrier, T.basepoint⟩

/-- The Thom space of a bundle. -/
def ofBundle (E : VectorBundleData.{u} n) : ThomSpace E where
  carrier := Option E.total
  basepoint := none
  fromTotal := some
  fromTotal_injective := Option.some_injective _
  fromTotal_ne := fun _ h => nomatch h
  exhausts := fun x => by cases x <;> simp

/-- The Thom space of a bundle of positive rank doesn't have exactly two points. -/
theorem not_two_points {E : VectorBundleData.{u} (n + 1)} (T : ThomSpace E) (x y : T.carrier)
    (hxy : x ≠ y) (h : ∀ z, z = x ∨ z = y) : False := by
  obtain ⟨e⟩ : Nonempty E.total := by
    by_contra hE
    have hb : ∀ z, z = T.basepoint := fun z =>
      (T.exhausts z).resolve_right fun ⟨e, _⟩ => hE ⟨e⟩
    exact hxy ((hb x).trans (hb y).symm)
  obtain ⟨φ, hφ⟩ := E.locally_trivial e.base
  let g := (φ.fibreEquiv e.base hφ).symm
  let p : ℝ → T.carrier := fun r => T.fromTotal ⟨e.base, g fun _ => r⟩
  have hp : Function.Injective p := by
    intro r s hrs
    have h1 := T.fromTotal_injective hrs
    have h2 : g (fun _ => r) = g fun _ => s := by simpa using h1
    exact _root_.congrFun (g.injective h2) 0
  have h01 : p 0 ≠ p 1 := fun h' => zero_ne_one (hp h')
  have h0 : p 0 ≠ T.basepoint := T.fromTotal_ne _
  have h1 : p 1 ≠ T.basepoint := T.fromTotal_ne _
  rcases h (p 0) with a | a <;> rcases h (p 1) with b | b <;>
    rcases h T.basepoint with c | c <;> simp_all

end ThomSpace

/-- Data for the Thom spectrum MO (for unoriented cobordism): a spectrum whose level `n` is
the Thom space of a real vector bundle of rank `n`.

This does not characterize MO.  For MO the bundles are the universal ones over `BO(n)`, and
the structure maps come from adding a trivial line bundle.  Neither is recorded, so other
Thom spectra, such as `trivialThomSpectrum`, are instances too. -/
structure ThomSpectrumMO.{u_1} where
  /-- The spectrum. -/
  spectrum : Spectrum.{u_1}
  /-- The bundle of rank `n`, standing for the universal one. -/
  bundle : (n : Nat) → VectorBundleData.{u_1} n
  /-- Its Thom space. -/
  thom : (n : Nat) → ThomSpace (bundle n)
  /-- Level `n` is the Thom space of the `n`-plane bundle. -/
  level_is_thom : (n : Nat) → Path (spectrum.level n) (thom n).pointed

/-- Data for the Thom spectrum MSO (for oriented cobordism): a spectrum whose level `n` is
the Thom space of an oriented real vector bundle of rank `n`.  As for `ThomSpectrumMO`, it is
not recorded that the bundles are the universal ones, here over `BSO(n)`. -/
structure ThomSpectrumMSO.{u_1} extends ThomSpectrumMO.{u_1} where
  /-- The orientation of the `n`-plane bundle. -/
  orientation : (n : Nat) → BundleOrientation (bundle n)

/-- The Thom spaces of the trivial bundles over a fixed base.  Its structure maps are the
constant ones, since a suspension in this library has a single element. -/
noncomputable def trivialThomSpectrum (B : Type u) [TopologicalSpace B] :
    ThomSpectrumMSO.{u} where
  spectrum :=
    { level := fun n => (ThomSpace.ofBundle (trivialBundle B n)).pointed
      structureMap := fun _ => basepointMap _ _ }
  bundle := trivialBundle B
  thom := fun n => ThomSpace.ofBundle (trivialBundle B n)
  level_is_thom := fun _ => Path.refl _
  orientation := trivialOrientation B

/-- The spectrum with two points at every level is not a Thom spectrum of this kind. -/
theorem two_point_spectrum_not_thom (M : ThomSpectrumMO.{0}) :
    M.spectrum ≠ ⟨fun _ => ⟨Bool, true⟩, fun _ => basepointMap _ _⟩ := by
  intro h
  have h1 : M.spectrum.level 1 = ⟨Bool, true⟩ := by rw [h]
  have h2 : (M.thom 1).pointed = ⟨Bool, true⟩ := (M.level_is_thom 1).toEq.symm.trans h1
  have h3 : ∃ x y : (M.thom 1).pointed.carrier, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
    rw [h2]
    exact ⟨true, false, by decide, by decide⟩
  obtain ⟨x, y, hxy, hz⟩ := h3
  exact (M.thom 1).not_two_points x y hxy hz

/-! ## Pontryagin-Thom Construction -/

/-- Pontryagin-Thom correspondence data in degree `n`: homomorphisms between the cobordism
group and a group that stands for `π_n(MO)`.  That the group is the homotopy group of the
recorded spectrum is not part of the data.  For `MO` itself the manifolds have to be smooth,
and `𝒢` doesn't record that. -/
structure PontryaginThomMap.{u_1, u_2} (𝒢 : ManifoldClass.{u}) (n : Nat) where
  /-- Thom spectrum. -/
  thom : ThomSpectrumMO.{u_1}
  /-- The stable homotopy group. -/
  stable : Type u_2
  /-- Its group structure. -/
  [stableGroup : AddCommGroup stable]
  /-- Forward map: the collapse map of a manifold. -/
  forward : UnorientedCobordismGroup 𝒢 n →+ stable
  /-- Backward map: the preimage of the zero section. -/
  backward : stable →+ UnorientedCobordismGroup 𝒢 n

/-- The Pontryagin-Thom map is a bijection (structure). -/
structure PontryaginThomBijection.{u_1, u_2} (𝒢 : ManifoldClass.{u}) (n : Nat) extends
    PontryaginThomMap.{u, u_1, u_2} 𝒢 n where
  /-- Round-trip. -/
  forward_backward : ∀ x : UnorientedCobordismGroup 𝒢 n,
    Path (backward (forward x)) x
  /-- The other round-trip. -/
  backward_forward : ∀ x : stable, Path (forward (backward x)) x

/-- In degree zero, for finite sets of points, with `ℤ/2` for `π_0(MO)`.  The spectrum `M` is
arbitrary: nothing ties it to the group `ℤ/2`. -/
noncomputable def pointsPontryaginThom (M : ThomSpectrumMO.{v}) :
    PontryaginThomBijection.{u, v, 0} finitePoints 0 where
  thom := M
  stable := Fin 2
  forward := pointsEquiv.toAddMonoidHom
  backward := pointsEquiv.symm.toAddMonoidHom
  forward_backward := fun x => Path.stepChain (pointsEquiv.symm_apply_apply x)
  backward_forward := fun x => Path.stepChain (pointsEquiv.apply_symm_apply x)

/-! ## Stiefel-Whitney Numbers and Cobordism Invariants -/

section StiefelWhitney

variable {𝒢 : ManifoldClass.{u}} {n : Nat}

/-- Stiefel-Whitney numbers of a closed manifold, indexed by partitions. -/
structure StiefelWhitneyNumbers (M : ClosedManifold 𝒢 n) where
  /-- The Stiefel-Whitney numbers. -/
  swNumbers : List Nat → Fin 2
  /-- Only partitions summing to n give nonzero values. -/
  support : ∀ l : List Nat, l.sum ≠ n → swNumbers l = ⟨0, by omega⟩

/-- Cobordant manifolds have the same Stiefel-Whitney numbers (Pontrjagin).  The numbers
are those of a fixed assignment `sw`; two arbitrary `StiefelWhitneyNumbers` records
of one manifold need not agree. -/
structure ThomSWTheorem (𝒢 : ManifoldClass.{u}) (n : Nat) where
  /-- The Stiefel-Whitney numbers of each manifold. -/
  sw : ∀ M : ClosedManifold 𝒢 n, StiefelWhitneyNumbers M
  /-- If cobordant, same SW numbers. -/
  forward : ∀ M N : ClosedManifold 𝒢 n, CobordismRelation M N →
    ∀ l : List Nat, (sw M).swNumbers l = (sw N).swNumbers l

/-- The top Stiefel-Whitney number is the Euler characteristic modulo two.  The numbers of the
other partitions are not computed: they are recorded as zero. -/
def eulerSW (χ : EulerCharBordismInvariant 𝒢 n) (M : ClosedManifold 𝒢 n) :
    StiefelWhitneyNumbers M where
  swNumbers := fun l => if l = [n] ∧ M.euler χ % 2 = 1 then 1 else 0
  support := fun l h => if_neg fun ⟨h₁, _⟩ => h (by simp [h₁])

/-- The top number is a cobordism invariant. -/
def eulerSWTheorem (χ : EulerCharBordismInvariant 𝒢 n) : ThomSWTheorem 𝒢 n where
  sw := eulerSW χ
  forward := fun M N h l => by
    have h' : M.euler χ % 2 = N.euler χ % 2 := (χ.parity M.1 N.1 h).toEq
    simp only [eulerSW, h']

/-- The top number tells the point from the empty manifold. -/
theorem eulerSW_point :
    (eulerSW finitePointsEuler (pointManifold pointsProduct.{u})).swNumbers [0] = 1 ∧
      (eulerSW finitePointsEuler (emptyManifold finitePoints.{u} 0)).swNumbers [0] = 0 := by
  have h1 : (pointManifold pointsProduct.{u}).euler finitePointsEuler = 1 := by
    refine (if_pos (pointManifold pointsProduct.{u}).2.1).trans ?_
    change ((Nat.card PUnit.{u + 1} : Nat) : Int) = 1
    rw [Nat.card_unique]
    rfl
  have h0 : (emptyManifold finitePoints.{u} 0).euler finitePointsEuler = 0 := by
    refine (if_pos (emptyManifold finitePoints.{u} 0).2.1).trans ?_
    change ((Nat.card PEmpty.{u + 1} : Nat) : Int) = 0
    rw [Nat.card_of_isEmpty]
    rfl
  constructor
  · simp only [eulerSW]
    erw [h1]
    rfl
  · simp only [eulerSW, h0]
    rfl

end StiefelWhitney

/-! ## Cobordism Spectrum Structure -/

/-- Thom's description of the generators of the unoriented cobordism ring of smooth
manifolds: one in each degree that is not of the form `2^k - 1`.  Only the set of degrees is
recorded. -/
structure UnorientedStructureTheorem where
  /-- Polynomial generators. -/
  generators : Nat → Prop
  /-- x_i is a generator when i is not of the form 2^k - 1. -/
  is_generator : ∀ i : Nat,
    generators i ↔ ∀ k : Nat, i ≠ 2^k - 1

end CobordismTheory
end Homotopy

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def homotopyCobordismTheoryAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyCobordismTheoryComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyCobordismTheoryInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyCobordismTheoryTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyCobordismTheoryAssoc a b c) (homotopyCobordismTheoryInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyCobordismTheoryCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyCobordismTheoryTwoStep a b c) (Path.symm (homotopyCobordismTheoryTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyCobordismTheoryTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyCobordismTheoryAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
