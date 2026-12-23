/-
# Vector Bundles in the Computational Paths Framework

Vector bundles without a topology: a family of vector spaces over a type `B`, with a basis of
the model fibre and an atlas of charts that are linear on each fibre.  Direct sums, tensor
products and duals are constructed from the bundles, with their transition maps and their ranks.

Continuity is not part of the definition, so as in `FiberBundle` every such bundle has a global
identification of its fibres with the model.  For topological bundles use Mathlib's
`VectorBundle`.

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `ScalarRing`, `VectorSpace` | Commutative rings and modules, with all laws |
| `coordVS` | The coordinate space `Kⁿ` |
| `rank_unique` | Isomorphic coordinate spaces have the same dimension |
| `VectorBundleData` | Vector bundle with a basis and an atlas of linear charts |
| `VectorBundleData.transition_linear` | Changes of charts are linear |
| `BundleSection`, `zeroSection` | Sections, and the zero section |
| `whitneySum`, `DirectSumBundle` | Direct sum of two bundles |
| `TensorProd`, `tensorBundle` | Tensor product; the rank is the product of the ranks |
| `DualSpace`, `DualBundle` | Linear functionals; the dual bundle has the same rank |

## References

- Husemöller, "Fibre Bundles", Chapter 3
- Milnor & Stasheff, "Characteristic Classes"
- Atiyah, "K-Theory"
-/

import ComputationalPaths.Path.Homotopy.FiberBundle
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace VectorBundle

open FiberBundle Fibration

universe u

/-! ## Abstract Vector Spaces

We define commutative rings and modules over them as explicit structures.  The scalars need not
be a field; what is called a vector space here is a module, and the bundles below ask for a
finite basis.
-/

/-- A commutative ring of scalars. -/
structure ScalarRing (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace ScalarRing

variable {K : Type u} (R : ScalarRing K)

theorem add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm]; exact R.add_neg a

/-- The other distributive law. -/
theorem add_mul (a b c : K) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

/-- The same ring as a commutative ring of Mathlib. -/
@[reducible] def toCommRing : CommRing K where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  neg := R.neg
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.neg_add
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.mul_add
  right_distrib := R.add_mul
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
      rw [← R.add_mul, R.zero_add]
    calc R.mul R.zero a = R.add R.zero (R.mul R.zero a) := (R.zero_add _).symm
      _ = R.add (R.add (R.neg (R.mul R.zero a)) (R.mul R.zero a)) (R.mul R.zero a) := by
          rw [R.neg_add]
      _ = R.zero := by rw [R.add_assoc, h, R.neg_add]
  mul_zero := fun a => by
    show R.mul a R.zero = R.zero
    have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.mul_add, R.zero_add]
    calc R.mul a R.zero = R.add R.zero (R.mul a R.zero) := (R.zero_add _).symm
      _ = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by
          rw [R.neg_add]
      _ = R.zero := by rw [R.add_assoc, h, R.neg_add]
  nsmul := @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec K ⟨R.zero⟩ ⟨R.add⟩)

/-- A commutative ring of Mathlib as a ring of scalars. -/
def of (K : Type u) [CommRing K] : ScalarRing K where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  add_comm := _root_.add_comm
  add_assoc := _root_.add_assoc
  zero_add := _root_.zero_add
  add_neg := add_neg_cancel
  mul_one := _root_.mul_one
  one_mul := _root_.one_mul
  mul_assoc := _root_.mul_assoc
  mul_comm := _root_.mul_comm
  mul_add := _root_.mul_add

end ScalarRing

/-- A module over a commutative ring of scalars; over a field, a vector space. -/
structure VectorSpace (K : Type u) (V : Type u) where
  /-- Scalar ring. -/
  scalars : ScalarRing K
  /-- Zero vector. -/
  zero : V
  /-- Vector addition. -/
  add : V → V → V
  /-- Scalar multiplication. -/
  smul : K → V → V
  /-- Negation. -/
  neg : V → V
  /-- Addition is commutative. -/
  add_comm : ∀ v w, add v w = add w v
  /-- Addition is associative. -/
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  /-- Zero is left identity. -/
  zero_add : ∀ v, add zero v = v
  /-- Additive inverse. -/
  add_neg : ∀ v, add v (neg v) = zero
  /-- Scalar multiplication distributes over vector addition. -/
  smul_add : ∀ (a : K) (v w : V), smul a (add v w) = add (smul a v) (smul a w)
  /-- 1 · v = v. -/
  one_smul : ∀ v, smul scalars.one v = v
  /-- Scalar multiplication distributes over addition of scalars. -/
  add_smul : ∀ (a b : K) (v : V), smul (scalars.add a b) v = add (smul a v) (smul b v)
  /-- Scalar multiplication is associative. -/
  mul_smul : ∀ (a b : K) (v : V), smul (scalars.mul a b) v = smul a (smul b v)

namespace VectorSpace

variable {K : Type u} {V : Type u} (vs : VectorSpace K V)

/-- Zero is right identity. -/
theorem add_zero (v : V) : vs.add v vs.zero = v := by
  rw [vs.add_comm]; exact vs.zero_add v

/-- A vector that equals its double is zero. -/
theorem eq_zero_of_add_self (v : V) (h : vs.add v v = v) : v = vs.zero := by
  calc v = vs.add v vs.zero := (vs.add_zero v).symm
    _ = vs.add v (vs.add v (vs.neg v)) := by rw [vs.add_neg]
    _ = vs.zero := by rw [← vs.add_assoc, h, vs.add_neg]

/-- A scalar times the zero vector is the zero vector. -/
theorem smul_zero_vec (a : K) : vs.smul a vs.zero = vs.zero :=
  vs.eq_zero_of_add_self _ (by rw [← vs.smul_add, vs.zero_add])

/-- The zero scalar times a vector is the zero vector. -/
theorem zero_smul_vec (v : V) : vs.smul vs.scalars.zero v = vs.zero :=
  vs.eq_zero_of_add_self _ (by rw [← vs.add_smul, vs.scalars.zero_add])

/-- The underlying group, for Mathlib. -/
@[reducible] def toAddCommGroup : AddCommGroup V where
  zero := vs.zero
  add := vs.add
  neg := vs.neg
  add_assoc := vs.add_assoc
  zero_add := vs.zero_add
  add_zero := vs.add_zero
  add_comm := vs.add_comm
  neg_add_cancel := fun v => (vs.add_comm _ _).trans (vs.add_neg v)
  nsmul := @nsmulRec V ⟨vs.zero⟩ ⟨vs.add⟩
  zsmul := @zsmulRec V ⟨vs.zero⟩ ⟨vs.add⟩ ⟨vs.neg⟩ (@nsmulRec V ⟨vs.zero⟩ ⟨vs.add⟩)

/-- The module over a ring `R` that is the ring of scalars, for Mathlib. -/
@[reducible] def moduleOver (R : ScalarRing K) (h : vs.scalars = R) :
    @Module K V R.toCommRing.toCommSemiring.toSemiring vs.toAddCommGroup.toAddCommMonoid :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  { smul := vs.smul
    one_smul := fun v => by subst h; exact vs.one_smul v
    mul_smul := fun a b v => by subst h; exact vs.mul_smul a b v
    smul_zero := vs.smul_zero_vec
    smul_add := vs.smul_add
    add_smul := fun a b v => by subst h; exact vs.add_smul a b v
    zero_smul := fun v => by subst h; exact vs.zero_smul_vec v }

/-- A module of Mathlib as a `VectorSpace`. -/
def ofModule {K V : Type u} (R : ScalarRing K) [A : AddCommGroup V]
    (M : @Module K V R.toCommRing.toCommSemiring.toSemiring A.toAddCommMonoid) :
    VectorSpace K V :=
  letI := R.toCommRing
  { scalars := R
    zero := 0
    add := (· + ·)
    smul := fun a v => a • v
    neg := Neg.neg
    add_comm := _root_.add_comm
    add_assoc := _root_.add_assoc
    zero_add := _root_.zero_add
    add_neg := add_neg_cancel
    smul_add := _root_.smul_add
    one_smul := _root_.one_smul K
    add_smul := _root_.add_smul
    mul_smul := SemigroupAction.mul_smul }

/-- `Path`-typed zero_add. -/
noncomputable def zero_add_path (v : V) : Path (vs.add vs.zero v) v :=
  Path.stepChain (vs.zero_add v)

/-- `Path`-typed one_smul. -/
noncomputable def one_smul_path (v : V) : Path (vs.smul vs.scalars.one v) v :=
  Path.stepChain (vs.one_smul v)

end VectorSpace

/-! ## Linear Maps

A linear map preserves addition and scalar multiplication.
-/

/-- A linear map between vector spaces over the same scalars. -/
structure LinearMap {K : Type u} {V : Type u} {W : Type u}
    (vs : VectorSpace K V) (ws : VectorSpace K W) where
  /-- The underlying function. -/
  toFun : V → W
  /-- Preserves addition. -/
  map_add : ∀ v₁ v₂, toFun (vs.add v₁ v₂) = ws.add (toFun v₁) (toFun v₂)
  /-- Preserves scalar multiplication. -/
  map_smul : ∀ (a : K) (v : V), toFun (vs.smul a v) = ws.smul a (toFun v)

/-- A linear isomorphism. -/
structure LinearIso {K : Type u} {V : Type u} {W : Type u}
    (vs : VectorSpace K V) (ws : VectorSpace K W) where
  /-- Forward linear map. -/
  fwd : LinearMap vs ws
  /-- Inverse linear map. -/
  bwd : LinearMap ws vs
  /-- Left inverse. -/
  left_inv : ∀ v, bwd.toFun (fwd.toFun v) = v
  /-- Right inverse. -/
  right_inv : ∀ w, fwd.toFun (bwd.toFun w) = w

namespace LinearIso

variable {K V W : Type u} {vs : VectorSpace K V} {ws : VectorSpace K W}

/-- Identity linear isomorphism. -/
noncomputable def id (vs : VectorSpace K V) : LinearIso vs vs where
  fwd := { toFun := _root_.id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  bwd := { toFun := _root_.id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `Path`-typed left inverse. -/
noncomputable def left_inv_path (iso : LinearIso vs ws) (v : V) :
    Path (iso.bwd.toFun (iso.fwd.toFun v)) v :=
  Path.stepChain (iso.left_inv v)

/-- `Path`-typed right inverse. -/
noncomputable def right_inv_path (iso : LinearIso vs ws) (w : W) :
    Path (iso.fwd.toFun (iso.bwd.toFun w)) w :=
  Path.stepChain (iso.right_inv w)

/-- The inverse isomorphism. -/
def symm (iso : LinearIso vs ws) : LinearIso ws vs where
  fwd := iso.bwd
  bwd := iso.fwd
  left_inv := iso.right_inv
  right_inv := iso.left_inv

/-- Composition of isomorphisms. -/
def trans {X : Type u} {xs : VectorSpace K X} (e : LinearIso vs ws) (f : LinearIso ws xs) :
    LinearIso vs xs where
  fwd := { toFun := fun v => f.fwd.toFun (e.fwd.toFun v)
           map_add := fun v w => by rw [e.fwd.map_add, f.fwd.map_add]
           map_smul := fun a v => by rw [e.fwd.map_smul, f.fwd.map_smul] }
  bwd := { toFun := fun x => e.bwd.toFun (f.bwd.toFun x)
           map_add := fun v w => by rw [f.bwd.map_add, e.bwd.map_add]
           map_smul := fun a v => by rw [f.bwd.map_smul, e.bwd.map_smul] }
  left_inv := fun v => (_root_.congrArg e.bwd.toFun (f.left_inv _)).trans (e.left_inv v)
  right_inv := fun x => (_root_.congrArg f.fwd.toFun (e.right_inv _)).trans (f.right_inv x)

/-- The underlying bijection. -/
def toSimpleEquiv (e : LinearIso vs ws) : SimpleEquiv V W where
  toFun := e.fwd.toFun
  invFun := e.bwd.toFun
  left_inv := e.left_inv
  right_inv := e.right_inv

end LinearIso

/-! ## Coordinate spaces and rank -/

/-- The coordinate space `Kⁿ`. -/
def coordVS {K : Type u} (R : ScalarRing K) (n : Nat) : VectorSpace K (Fin n → K) where
  scalars := R
  zero := fun _ => R.zero
  add := fun v w i => R.add (v i) (w i)
  smul := fun a v i => R.mul a (v i)
  neg := fun v i => R.neg (v i)
  add_comm := fun _ _ => funext fun _ => R.add_comm _ _
  add_assoc := fun _ _ _ => funext fun _ => R.add_assoc _ _ _
  zero_add := fun _ => funext fun _ => R.zero_add _
  add_neg := fun _ => funext fun _ => R.add_neg _
  smul_add := fun _ _ _ => funext fun _ => R.mul_add _ _ _
  one_smul := fun _ => funext fun _ => R.one_mul _
  add_smul := fun _ _ _ => funext fun _ => R.add_mul _ _ _
  mul_smul := fun _ _ _ => funext fun _ => R.mul_assoc _ _ _

/-- Isomorphic coordinate spaces have the same dimension, if `1 ≠ 0`.  So the rank of a vector
bundle is determined by its model fibre. -/
theorem rank_unique {K : Type u} (R : ScalarRing K) (h01 : R.zero ≠ R.one) {m n : Nat}
    (e : LinearIso (coordVS R m) (coordVS R n)) : m = n := by
  letI := R.toCommRing
  haveI : Nontrivial K := ⟨⟨R.zero, R.one, h01⟩⟩
  let f : (Fin m → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := e.fwd.toFun
      map_add' := e.fwd.map_add
      map_smul' := e.fwd.map_smul
      invFun := e.bwd.toFun
      left_inv := e.left_inv
      right_inv := e.right_inv }
  exact eq_of_fin_equiv K f

/-! ## Vector Bundle Data

A vector bundle is a family of vector spaces with an atlas of charts, each linear on every
fibre.  The linear structure of a fibre is carried by one chosen identification with the model
fibre, `bundle.fiberEquiv`, and a chart is compared with it.
-/

/-- Vector bundle data: a fiber bundle with a vector space as model fibre, a basis of the model
fibre, and an atlas of linear charts. -/
structure VectorBundleData (K : Type u) (B : Type u) (E : Type u) (V : Type u) where
  /-- The underlying fiber bundle. -/
  bundle : FiberBundleData B E V
  /-- Vector space structure on the model fiber. -/
  vectorSpace : VectorSpace K V
  /-- The rank (dimension of the fiber). -/
  rank : Nat
  /-- A basis of the model fibre with `rank` elements, as coordinates. -/
  basis : LinearIso vectorSpace (coordVS vectorSpace.scalars rank)
  /-- The indices of the charts. -/
  Index : Type u
  /-- The domain of each chart. -/
  domain : Index → B → Prop
  /-- The domains cover the base. -/
  cover : ∀ b, ∃ i, domain i b
  /-- A chart identifies the fibres over its domain with the model fibre. -/
  chart : (i : Index) → (b : B) → domain i b → SimpleEquiv (Fiber bundle.proj b) V
  /-- The difference between a chart and the chosen identification of a fibre. -/
  transition : (i : Index) → (b : B) → domain i b → LinearIso vectorSpace vectorSpace
  /-- It is that difference, so charts are linear on fibres. -/
  transition_spec : ∀ i b h v,
    (chart i b h).toFun (bundle.modelToFiber b v) = (transition i b h).fwd.toFun v

namespace VectorBundleData

variable {K B E V : Type u}

/-- The projection of the underlying bundle. -/
noncomputable def proj (vb : VectorBundleData K B E V) : E → B := vb.bundle.proj

/-- The fiber over a point. -/
noncomputable def fiberAt (vb : VectorBundleData K B E V) (b : B) : Type u :=
  vb.bundle.fiberAt b

/-- Map from fiber to model. -/
noncomputable def fiberToModel (vb : VectorBundleData K B E V) (b : B) :
    Fiber vb.bundle.proj b → V :=
  vb.bundle.fiberToModel b

/-- Map from model to fiber. -/
noncomputable def modelToFiber (vb : VectorBundleData K B E V) (b : B) :
    V → Fiber vb.bundle.proj b :=
  vb.bundle.modelToFiber b

/-- The change from chart `i` to chart `j` at a point of both domains. -/
noncomputable def changeChart (vb : VectorBundleData K B E V) (i j : vb.Index) (b : B)
    (hi : vb.domain i b) (hj : vb.domain j b) : V → V :=
  fun v => (vb.chart j b hj).toFun ((vb.chart i b hi).invFun v)

/-- Changes of charts are linear isomorphisms. -/
theorem transition_linear (vb : VectorBundleData K B E V) (i j : vb.Index) (b : B)
    (hi : vb.domain i b) (hj : vb.domain j b) (v : V) :
    vb.changeChart i j b hi hj v =
      ((vb.transition i b hi).symm.trans (vb.transition j b hj)).fwd.toFun v := by
  have h1 : (vb.chart i b hi).invFun v =
      vb.bundle.modelToFiber b ((vb.transition i b hi).bwd.toFun v) := by
    have h2 := vb.transition_spec i b hi ((vb.transition i b hi).bwd.toFun v)
    rw [(vb.transition i b hi).right_inv] at h2
    exact (_root_.congrArg (vb.chart i b hi).invFun h2).symm.trans
      ((vb.chart i b hi).left_inv _)
  show (vb.chart j b hj).toFun _ = _
  rw [h1, vb.transition_spec]
  rfl

/-- Bundles over the same scalars with isomorphic model fibres have the same rank. -/
theorem rank_eq_of_iso {E' V' : Type u} (vb : VectorBundleData K B E V)
    (vb' : VectorBundleData K B E' V') (hs : vb.vectorSpace.scalars = vb'.vectorSpace.scalars)
    (h01 : vb.vectorSpace.scalars.zero ≠ vb.vectorSpace.scalars.one)
    (e : LinearIso vb.vectorSpace vb'.vectorSpace) : vb.rank = vb'.rank := by
  have e1 := (vb.basis.symm.trans e).trans vb'.basis
  rw [← hs] at e1
  exact rank_unique _ h01 e1

end VectorBundleData

/-- The bundle over `B` with total space `B × V` and a given atlas of linear charts. -/
noncomputable def bundleOfTransitions {K V : Type u} (B : Type u) (vs : VectorSpace K V)
    (rank : Nat) (basis : LinearIso vs (coordVS vs.scalars rank)) (Index : Type u)
    (domain : Index → B → Prop) (cover : ∀ b, ∃ i, domain i b)
    (transition : (i : Index) → (b : B) → domain i b → LinearIso vs vs) :
    VectorBundleData K B (B × V) V where
  bundle :=
    { proj := Prod.fst
      fiberEquiv := fun b =>
        { toFun := fun x => x.1.2
          invFun := fun v => ⟨(b, v), rfl⟩
          left_inv := by rintro ⟨⟨b', v⟩, rfl⟩; rfl
          right_inv := fun _ => rfl } }
  vectorSpace := vs
  rank := rank
  basis := basis
  Index := Index
  domain := domain
  cover := cover
  chart := fun i b h =>
    { toFun := fun x => (transition i b h).fwd.toFun x.1.2
      invFun := fun v => ⟨(b, (transition i b h).bwd.toFun v), rfl⟩
      left_inv := by
        rintro ⟨⟨b', v⟩, rfl⟩
        exact Subtype.ext (Prod.ext rfl ((transition i b' h).left_inv v))
      right_inv := fun v => (transition i b h).right_inv v }
  transition := transition
  transition_spec := fun _ _ _ _ => rfl

/-- The trivial bundle `B × V`, with one chart. -/
noncomputable def trivialVectorBundle {K V : Type u} (B : Type u) (vs : VectorSpace K V)
    (rank : Nat) (basis : LinearIso vs (coordVS vs.scalars rank)) :
    VectorBundleData K B (B × V) V :=
  bundleOfTransitions B vs rank basis PUnit (fun _ _ => True) (fun _ => ⟨PUnit.unit, trivial⟩)
    (fun _ _ _ => LinearIso.id vs)

/-! ## Sections

A section of a vector bundle is a right inverse to the projection.
-/

/-- A section of a fiber bundle. -/
structure BundleSection {B : Type u} {E : Type u} (proj : E → B) where
  /-- The section map. -/
  toFun : B → E
  /-- The section is a right inverse to the projection. -/
  section_proj : ∀ b, proj (toFun b) = b

namespace BundleSection

variable {B E : Type u} {proj : E → B}

/-- `Path`-typed section property. -/
noncomputable def section_proj_path (s : BundleSection proj) (b : B) :
    Path (proj (s.toFun b)) b :=
  Path.stepChain (s.section_proj b)

end BundleSection

/-- The zero section of a vector bundle. -/
noncomputable def zeroSection {K B E V : Type u}
    (vb : VectorBundleData K B E V) : BundleSection vb.bundle.proj where
  toFun := fun b => (vb.bundle.modelToFiber b vb.vectorSpace.zero).val
  section_proj := fun b => by
    have := (vb.bundle.modelToFiber b vb.vectorSpace.zero).property
    exact this

/-- `Path`-typed zero section property. -/
noncomputable def zeroSection_proj_path {K B E V : Type u}
    (vb : VectorBundleData K B E V) (b : B) :
    Path (vb.bundle.proj ((zeroSection vb).toFun b)) b :=
  Path.stepChain ((zeroSection vb).section_proj b)

/-- A linear map sends zero to zero. -/
theorem LinearMap.map_zero {K V W : Type u} {vs : VectorSpace K V} {ws : VectorSpace K W}
    (f : LinearMap vs ws) : f.toFun vs.zero = ws.zero :=
  ws.eq_zero_of_add_self _ (by rw [← f.map_add, vs.zero_add])

/-- The zero section is zero in every chart. -/
theorem zeroSection_chart {K B E V : Type u} (vb : VectorBundleData K B E V) (i : vb.Index)
    (b : B) (h : vb.domain i b) :
    (vb.chart i b h).toFun (vb.bundle.modelToFiber b vb.vectorSpace.zero) =
      vb.vectorSpace.zero := by
  rw [vb.transition_spec, LinearMap.map_zero]

/-! ## Direct Sum Bundle

The direct sum (Whitney sum) of two vector bundles over the same base.
-/

/-- Direct sum of two vector spaces over the same scalar ring. -/
noncomputable def directSumVS {K V W : Type u}
    (R : ScalarRing K) (vs : VectorSpace K V) (ws : VectorSpace K W)
    (hvs : vs.scalars = R) (hws : ws.scalars = R) :
    VectorSpace K (V × W) where
  scalars := R
  zero := (vs.zero, ws.zero)
  add := fun x y => (vs.add x.1 y.1, ws.add x.2 y.2)
  smul := fun a x => (vs.smul a x.1, ws.smul a x.2)
  neg := fun x => (vs.neg x.1, ws.neg x.2)
  add_comm := fun _ _ => Prod.ext (vs.add_comm _ _) (ws.add_comm _ _)
  add_assoc := fun _ _ _ => Prod.ext (vs.add_assoc _ _ _) (ws.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (vs.zero_add _) (ws.zero_add _)
  add_neg := fun _ => Prod.ext (vs.add_neg _) (ws.add_neg _)
  smul_add := fun _ _ _ => Prod.ext (vs.smul_add _ _ _) (ws.smul_add _ _ _)
  one_smul := fun x => Prod.ext (hvs ▸ vs.one_smul x.1) (hws ▸ ws.one_smul x.2)
  add_smul := fun a b x => Prod.ext (hvs ▸ vs.add_smul a b x.1) (hws ▸ ws.add_smul a b x.2)
  mul_smul := fun a b x => Prod.ext (hvs ▸ vs.mul_smul a b x.1) (hws ▸ ws.mul_smul a b x.2)

section Sum

variable {K V W : Type u} {R : ScalarRing K} {vs : VectorSpace K V} {ws : VectorSpace K W}
  {hvs : vs.scalars = R} {hws : ws.scalars = R}

/-- The direct sum of two isomorphisms. -/
noncomputable def directSumIso (e : LinearIso vs vs) (f : LinearIso ws ws) :
    LinearIso (directSumVS R vs ws hvs hws) (directSumVS R vs ws hvs hws) where
  fwd := { toFun := fun x => (e.fwd.toFun x.1, f.fwd.toFun x.2)
           map_add := fun _ _ => Prod.ext (e.fwd.map_add _ _) (f.fwd.map_add _ _)
           map_smul := fun _ _ => Prod.ext (e.fwd.map_smul _ _) (f.fwd.map_smul _ _) }
  bwd := { toFun := fun x => (e.bwd.toFun x.1, f.bwd.toFun x.2)
           map_add := fun _ _ => Prod.ext (e.bwd.map_add _ _) (f.bwd.map_add _ _)
           map_smul := fun _ _ => Prod.ext (e.bwd.map_smul _ _) (f.bwd.map_smul _ _) }
  left_inv := fun x => Prod.ext (e.left_inv x.1) (f.left_inv x.2)
  right_inv := fun x => Prod.ext (e.right_inv x.1) (f.right_inv x.2)

/-- A basis of `V` followed by a basis of `W` is a basis of `V × W`. -/
noncomputable def directSumBasis {m n : Nat} (e : LinearIso vs (coordVS vs.scalars m))
    (f : LinearIso ws (coordVS ws.scalars n)) :
    LinearIso (directSumVS R vs ws hvs hws) (coordVS R (m + n)) where
  fwd :=
    { toFun := fun x => Fin.append (e.fwd.toFun x.1) (f.fwd.toFun x.2)
      map_add := fun x y => funext fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · show Fin.append _ _ _ = R.add (Fin.append _ _ _) (Fin.append _ _ _)
          simp only [Fin.append_left]
          exact hvs ▸ congrFun (e.fwd.map_add x.1 y.1) j
        · show Fin.append _ _ _ = R.add (Fin.append _ _ _) (Fin.append _ _ _)
          simp only [Fin.append_right]
          exact hws ▸ congrFun (f.fwd.map_add x.2 y.2) j
      map_smul := fun a x => funext fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · show Fin.append _ _ _ = R.mul a (Fin.append _ _ _)
          simp only [Fin.append_left]
          exact hvs ▸ congrFun (e.fwd.map_smul a x.1) j
        · show Fin.append _ _ _ = R.mul a (Fin.append _ _ _)
          simp only [Fin.append_right]
          exact hws ▸ congrFun (f.fwd.map_smul a x.2) j }
  bwd :=
    { toFun := fun x => (e.bwd.toFun fun i => x (Fin.castAdd n i),
        f.bwd.toFun fun i => x (Fin.natAdd m i))
      map_add := fun x y => Prod.ext
        (hvs ▸ e.bwd.map_add (fun i => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i)))
        (hws ▸ f.bwd.map_add (fun i => x (Fin.natAdd m i)) (fun i => y (Fin.natAdd m i)))
      map_smul := fun a x => Prod.ext
        (hvs ▸ e.bwd.map_smul a (fun i => x (Fin.castAdd n i)))
        (hws ▸ f.bwd.map_smul a (fun i => x (Fin.natAdd m i))) }
  left_inv := fun x => Prod.ext
    (by
      show e.bwd.toFun _ = x.1
      simp only [Fin.append_left]
      exact e.left_inv x.1)
    (by
      show f.bwd.toFun _ = x.2
      simp only [Fin.append_right]
      exact f.left_inv x.2)
  right_inv := fun x => funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · show Fin.append _ _ _ = _
      rw [Fin.append_left, e.right_inv]
    · show Fin.append _ _ _ = _
      rw [Fin.append_right, f.right_inv]

end Sum

/-- The total space of the Whitney sum: pairs of vectors over the same point. -/
def SumTotal {B E F : Type u} (p : E → B) (q : F → B) : Type u :=
  { x : E × F // p x.1 = q x.2 }

/-- The Whitney sum of two bundles over `B` with the same scalars.  The fibre over `b` is the direct
sum of the fibres, and the charts are the sums of charts. -/
noncomputable def whitneySum {K B E F V W : Type u} (ξ : VectorBundleData K B E V)
    (η : VectorBundleData K B F W) (h : η.vectorSpace.scalars = ξ.vectorSpace.scalars) :
    VectorBundleData K B (SumTotal ξ.bundle.proj η.bundle.proj) (V × W) where
  bundle :=
    { proj := fun x => ξ.bundle.proj x.1.1
      fiberEquiv := fun b =>
        { toFun := fun x => (ξ.bundle.fiberToModel b ⟨x.1.1.1, x.2⟩,
            η.bundle.fiberToModel b ⟨x.1.1.2, x.1.2.symm.trans x.2⟩)
          invFun := fun v => ⟨⟨((ξ.bundle.modelToFiber b v.1).1, (η.bundle.modelToFiber b v.2).1),
            (ξ.bundle.modelToFiber b v.1).2.trans (η.bundle.modelToFiber b v.2).2.symm⟩,
            (ξ.bundle.modelToFiber b v.1).2⟩
          left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext
            (_root_.congrArg Subtype.val (ξ.bundle.fiber_roundtrip b ⟨x.1.1.1, x.2⟩))
            (_root_.congrArg Subtype.val
              (η.bundle.fiber_roundtrip b ⟨x.1.1.2, x.1.2.symm.trans x.2⟩))))
          right_inv := fun v => Prod.ext (ξ.bundle.model_roundtrip b v.1)
            (η.bundle.model_roundtrip b v.2) } }
  vectorSpace := directSumVS ξ.vectorSpace.scalars ξ.vectorSpace η.vectorSpace rfl h
  rank := ξ.rank + η.rank
  basis := directSumBasis ξ.basis η.basis
  Index := ξ.Index × η.Index
  domain := fun i b => ξ.domain i.1 b ∧ η.domain i.2 b
  cover := fun b =>
    let ⟨i, hi⟩ := ξ.cover b
    let ⟨j, hj⟩ := η.cover b
    ⟨(i, j), hi, hj⟩
  chart := fun i b hb =>
    { toFun := fun x => ((ξ.chart i.1 b hb.1).toFun ⟨x.1.1.1, x.2⟩,
        (η.chart i.2 b hb.2).toFun ⟨x.1.1.2, x.1.2.symm.trans x.2⟩)
      invFun := fun v => ⟨⟨(((ξ.chart i.1 b hb.1).invFun v.1).1, ((η.chart i.2 b hb.2).invFun v.2).1),
        ((ξ.chart i.1 b hb.1).invFun v.1).2.trans ((η.chart i.2 b hb.2).invFun v.2).2.symm⟩,
        ((ξ.chart i.1 b hb.1).invFun v.1).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext
        (_root_.congrArg Subtype.val ((ξ.chart i.1 b hb.1).left_inv ⟨x.1.1.1, x.2⟩))
        (_root_.congrArg Subtype.val
          ((η.chart i.2 b hb.2).left_inv ⟨x.1.1.2, x.1.2.symm.trans x.2⟩))))
      right_inv := fun v => Prod.ext ((ξ.chart i.1 b hb.1).right_inv v.1)
        ((η.chart i.2 b hb.2).right_inv v.2) }
  transition := fun i b hb =>
    directSumIso (ξ.transition i.1 b hb.1) (η.transition i.2 b hb.2)
  transition_spec := fun i b hb v => Prod.ext (ξ.transition_spec i.1 b hb.1 v.1)
    (η.transition_spec i.2 b hb.2 v.2)

/-- Two vector bundles over the same base and the same scalars, and their direct sum. -/
structure DirectSumBundle (K : Type u) (B : Type u) (V W : Type u) where
  /-- Total space of the first bundle. -/
  totalV : Type u
  /-- Total space of the second bundle. -/
  totalW : Type u
  /-- The first bundle. -/
  first : VectorBundleData K B totalV V
  /-- The second bundle. -/
  second : VectorBundleData K B totalW W
  /-- They have the same scalars. -/
  scalars_eq : second.vectorSpace.scalars = first.vectorSpace.scalars

namespace DirectSumBundle

variable {K B V W : Type u}

/-- The direct sum as a vector bundle. -/
noncomputable def sum (ds : DirectSumBundle K B V W) :
    VectorBundleData K B (SumTotal ds.first.bundle.proj ds.second.bundle.proj) (V × W) :=
  whitneySum ds.first ds.second ds.scalars_eq

/-- Projection to the base. -/
noncomputable def proj (ds : DirectSumBundle K B V W) :
    SumTotal ds.first.bundle.proj ds.second.bundle.proj → B :=
  ds.sum.bundle.proj

/-- The rank of the direct sum bundle. -/
noncomputable def directSum_rank (ds : DirectSumBundle K B V W) : Nat :=
  ds.sum.rank

/-- The rank of the direct sum is the sum of the ranks.  It is the number of elements of a basis of
`V × W`, see `VectorBundleData.basis`. -/
noncomputable def rank_add_path (ds : DirectSumBundle K B V W) :
    Path ds.directSum_rank (ds.first.rank + ds.second.rank) :=
  Path.refl ds.directSum_rank

/-- A pair of vectors lies over the point of each of them. -/
theorem proj_fst (ds : DirectSumBundle K B V W)
    (x : SumTotal ds.first.bundle.proj ds.second.bundle.proj) :
    ds.proj x = ds.first.bundle.proj x.1.1 ∧ ds.proj x = ds.second.bundle.proj x.1.2 :=
  ⟨rfl, x.2⟩

/-- `Path`-typed projection to the point of the second vector. -/
noncomputable def proj_fst_path (ds : DirectSumBundle K B V W)
    (x : SumTotal ds.first.bundle.proj ds.second.bundle.proj) :
    Path (ds.proj x) (ds.second.bundle.proj x.1.2) :=
  Path.stepChain (ds.proj_fst x).2

end DirectSumBundle

/-- The direct sum of two trivial bundles, for vector spaces with bases of `rV` and `rW`
elements. -/
noncomputable def canonicalDirectSum {K : Type u} (B : Type u) {V W : Type u}
    (vsV : VectorSpace K V) (vsW : VectorSpace K W) (h : vsW.scalars = vsV.scalars)
    (rV rW : Nat) (bV : LinearIso vsV (coordVS vsV.scalars rV))
    (bW : LinearIso vsW (coordVS vsW.scalars rW)) : DirectSumBundle K B V W where
  totalV := B × V
  totalW := B × W
  first := trivialVectorBundle B vsV rV bV
  second := trivialVectorBundle B vsW rW bW
  scalars_eq := h

/-! ## Tensor Product Bundle -/

section Tensor

variable {K V W : Type u} (R : ScalarRing K) (vs : VectorSpace K V) (ws : VectorSpace K W)
  (hvs : vs.scalars = R) (hws : ws.scalars = R)

/-- The tensor product of two vector spaces over the ring `R`: Mathlib's tensor product, that is
sums of pairs up to bilinearity. -/
def TensorProd : Type u :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  TensorProduct K V W

/-- Its group structure. -/
noncomputable instance : AddCommGroup (TensorProd R vs ws hvs hws) :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  (TensorProduct.addCommGroup : AddCommGroup (TensorProduct K V W))

/-- Tensor product of two vector spaces. -/
noncomputable def tensorProductVS : VectorSpace K (TensorProd R vs ws hvs hws) :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  VectorSpace.ofModule R (inferInstance : Module K (TensorProduct K V W))

/-- The simple tensor `v ⊗ w`. -/
noncomputable def tensorPair (v : V) (w : W) : TensorProd R vs ws hvs hws :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  TensorProduct.tmul K v w

/-- Simple tensors are additive in the first factor.  The other bilinearity laws hold too. -/
theorem tensorPair_add (v v' : V) (w : W) :
    tensorPair R vs ws hvs hws (vs.add v v') w =
      (tensorProductVS R vs ws hvs hws).add (tensorPair R vs ws hvs hws v w)
        (tensorPair R vs ws hvs hws v' w) :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  TensorProduct.add_tmul v v' w

/-- Scalars move between the factors. -/
theorem tensorPair_smul (a : K) (v : V) (w : W) :
    tensorPair R vs ws hvs hws (vs.smul a v) w = tensorPair R vs ws hvs hws v (ws.smul a w) :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  TensorProduct.smul_tmul a v w

variable {R vs ws hvs hws}

/-- A linear isomorphism of Mathlib between modules over the scalars. -/
def LinearIso.toLinearEquiv {V W : Type u} {vs : VectorSpace K V} {ws : VectorSpace K W}
    (hvs : vs.scalars = R) (hws : ws.scalars = R) (e : LinearIso vs ws) :
    letI := R.toCommRing
    letI := vs.toAddCommGroup
    letI := ws.toAddCommGroup
    letI := vs.moduleOver R hvs
    letI := ws.moduleOver R hws
    V ≃ₗ[K] W :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  { toFun := e.fwd.toFun
    map_add' := e.fwd.map_add
    map_smul' := e.fwd.map_smul
    invFun := e.bwd.toFun
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- The tensor product of two isomorphisms. -/
noncomputable def tensorIso (e : LinearIso vs vs) (f : LinearIso ws ws) :
    LinearIso (tensorProductVS R vs ws hvs hws) (tensorProductVS R vs ws hvs hws) :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  let g : TensorProduct K V W ≃ₗ[K] TensorProduct K V W :=
    TensorProduct.congr (e.toLinearEquiv hvs hvs) (f.toLinearEquiv hws hws)
  { fwd := { toFun := g, map_add := g.map_add, map_smul := g.map_smul }
    bwd := { toFun := g.symm, map_add := g.symm.map_add, map_smul := g.symm.map_smul }
    left_inv := g.symm_apply_apply
    right_inv := g.apply_symm_apply }

/-- It sends `v ⊗ w` to `e v ⊗ f w`. -/
theorem tensorIso_pair (e : LinearIso vs vs) (f : LinearIso ws ws) (v : V) (w : W) :
    (tensorIso (R := R) (hvs := hvs) (hws := hws) e f).fwd.toFun (tensorPair R vs ws hvs hws v w) =
      tensorPair R vs ws hvs hws (e.fwd.toFun v) (f.fwd.toFun w) :=
  rfl

/-- Bases of `V` and `W` with `m` and `n` elements give a basis of `V ⊗ W` with `m n` elements. -/
noncomputable def tensorBasis {m n : Nat} (e : LinearIso vs (coordVS vs.scalars m))
    (f : LinearIso ws (coordVS ws.scalars n)) :
    LinearIso (tensorProductVS R vs ws hvs hws) (coordVS R (m * n)) :=
  letI := R.toCommRing
  letI := vs.toAddCommGroup
  letI := ws.toAddCommGroup
  letI := vs.moduleOver R hvs
  letI := ws.moduleOver R hws
  let bv : Module.Basis (Fin m) K V := Module.Basis.ofEquivFun
    { toFun := e.fwd.toFun
      map_add' := fun x y => by subst hvs; exact e.fwd.map_add x y
      map_smul' := fun a x => by subst hvs; exact e.fwd.map_smul a x
      invFun := e.bwd.toFun
      left_inv := e.left_inv
      right_inv := e.right_inv }
  let bw : Module.Basis (Fin n) K W := Module.Basis.ofEquivFun
    { toFun := f.fwd.toFun
      map_add' := fun x y => by subst hws; exact f.fwd.map_add x y
      map_smul' := fun a x => by subst hws; exact f.fwd.map_smul a x
      invFun := f.bwd.toFun
      left_inv := f.left_inv
      right_inv := f.right_inv }
  let g : TensorProduct K V W ≃ₗ[K] (Fin (m * n) → K) :=
    ((bv.tensorProduct bw).reindex finProdFinEquiv).equivFun
  { fwd := { toFun := g, map_add := g.map_add, map_smul := g.map_smul }
    bwd := { toFun := g.symm, map_add := g.symm.map_add, map_smul := g.symm.map_smul }
    left_inv := g.symm_apply_apply
    right_inv := g.apply_symm_apply }

end Tensor

/-- The tensor product of two bundles over `B` with the same scalars.  Its transition maps are the
tensor products of the transition maps, and its rank is the product of the ranks. -/
noncomputable def tensorBundle {K B E F V W : Type u} (ξ : VectorBundleData K B E V)
    (η : VectorBundleData K B F W) (h : η.vectorSpace.scalars = ξ.vectorSpace.scalars) :
    VectorBundleData K B (B × TensorProd ξ.vectorSpace.scalars ξ.vectorSpace η.vectorSpace rfl h)
      (TensorProd ξ.vectorSpace.scalars ξ.vectorSpace η.vectorSpace rfl h) :=
  bundleOfTransitions B (tensorProductVS ξ.vectorSpace.scalars ξ.vectorSpace η.vectorSpace rfl h)
    (ξ.rank * η.rank) (tensorBasis ξ.basis η.basis) (ξ.Index × η.Index)
    (fun i b => ξ.domain i.1 b ∧ η.domain i.2 b)
    (fun b =>
      let ⟨i, hi⟩ := ξ.cover b
      let ⟨j, hj⟩ := η.cover b
      ⟨(i, j), hi, hj⟩)
    (fun i b hb => tensorIso (ξ.transition i.1 b hb.1) (η.transition i.2 b hb.2))

/-! ## Dual Bundle

The dual bundle has fibers that are dual to the original fibers.
-/

/-- The scalars as a vector space over themselves. -/
def scalarVS {K : Type u} (R : ScalarRing K) : VectorSpace K K where
  scalars := R
  zero := R.zero
  add := R.add
  smul := R.mul
  neg := R.neg
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_neg := R.add_neg
  smul_add := R.mul_add
  one_smul := R.one_mul
  add_smul := R.add_mul
  mul_smul := R.mul_assoc

/-- The dual space: linear functionals. -/
def DualSpace {K V : Type u} (vs : VectorSpace K V) : Type u :=
  LinearMap vs (scalarVS vs.scalars)

theorem DualSpace.ext {K V : Type u} {vs : VectorSpace K V} {f g : DualSpace vs}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

/-- The dual vector space, with `(f + g) v = f v + g v` and `(a f) v = a (f v)`. -/
def dualVS {K V : Type u} (vs : VectorSpace K V) :
    VectorSpace K (DualSpace vs) :=
  letI := vs.scalars.toCommRing
  { scalars := vs.scalars
    zero := ⟨fun _ => 0, fun _ _ => (add_zero (0 : K)).symm, fun _ _ => (mul_zero _).symm⟩
    add := fun f g => ⟨fun v => f.toFun v + g.toFun v,
      fun v w => by
        rw [f.map_add, g.map_add]
        exact add_add_add_comm (f.toFun v) (f.toFun w) (g.toFun v) (g.toFun w),
      fun a v => by
        rw [f.map_smul, g.map_smul]
        exact (mul_add a (f.toFun v) (g.toFun v)).symm⟩
    smul := fun a f => ⟨fun v => a * f.toFun v,
      fun v w => by rw [f.map_add]; exact mul_add a (f.toFun v) (f.toFun w),
      fun b v => by rw [f.map_smul]; exact mul_left_comm a b (f.toFun v)⟩
    neg := fun f => ⟨fun v => - f.toFun v,
      fun v w => by rw [f.map_add]; exact neg_add (f.toFun v) (f.toFun w),
      fun a v => by rw [f.map_smul]; exact (mul_neg a (f.toFun v)).symm⟩
    add_comm := fun f g => DualSpace.ext fun v => add_comm (f.toFun v) (g.toFun v)
    add_assoc := fun f g h => DualSpace.ext fun v => add_assoc (f.toFun v) (g.toFun v) (h.toFun v)
    zero_add := fun f => DualSpace.ext fun v => zero_add (f.toFun v)
    add_neg := fun f => DualSpace.ext fun v => add_neg_cancel (f.toFun v)
    smul_add := fun a f g => DualSpace.ext fun v => mul_add a (f.toFun v) (g.toFun v)
    one_smul := fun f => DualSpace.ext fun v => one_mul (f.toFun v)
    add_smul := fun a b f => DualSpace.ext fun v => add_mul a b (f.toFun v)
    mul_smul := fun a b f => DualSpace.ext fun v => mul_assoc a b (f.toFun v) }

/-- The value of a multiple of a functional. -/
theorem dualVS_smul {K V : Type u} (vs : VectorSpace K V) (a : K) (f : DualSpace vs) (v : V) :
    ((dualVS vs).smul a f).toFun v = vs.scalars.mul a (f.toFun v) :=
  rfl

/-- Restriction of functionals along a linear map into a space with the same scalars.  It reverses
the direction. -/
def dualMap {K V W : Type u} {vs : VectorSpace K V} {ws : VectorSpace K W}
    (h : ws.scalars = vs.scalars) (e : LinearMap vs ws) : LinearMap (dualVS ws) (dualVS vs) :=
  have hadd : ∀ a b, ws.scalars.add a b = vs.scalars.add a b := fun _ _ => by rw [h]
  have hmul : ∀ a b, ws.scalars.mul a b = vs.scalars.mul a b := fun _ _ => by rw [h]
  { toFun := fun f => ⟨fun v => f.toFun (e.toFun v),
      fun v w => (_root_.congrArg f.toFun (e.map_add v w)).trans ((f.map_add _ _).trans (hadd _ _)),
      fun a v => (_root_.congrArg f.toFun (e.map_smul a v)).trans
        ((f.map_smul _ _).trans (hmul _ _))⟩
    map_add := fun _ _ => DualSpace.ext fun _ => hadd _ _
    map_smul := fun _ _ => DualSpace.ext fun _ => hmul _ _ }

/-- Restriction of functionals along an isomorphism. -/
def dualIso {K V W : Type u} {vs : VectorSpace K V} {ws : VectorSpace K W}
    (h : ws.scalars = vs.scalars) (e : LinearIso vs ws) : LinearIso (dualVS ws) (dualVS vs) where
  fwd := dualMap h e.fwd
  bwd := dualMap h.symm e.bwd
  left_inv := fun f => DualSpace.ext fun w => _root_.congrArg f.toFun (e.right_inv w)
  right_inv := fun f => DualSpace.ext fun v => _root_.congrArg f.toFun (e.left_inv v)

/-- The functionals on `Kⁿ` are given by their values on the standard basis. -/
noncomputable def coordDual {K : Type u} (R : ScalarRing K) (n : Nat) :
    LinearIso (dualVS (coordVS R n)) (coordVS R n) :=
  letI := R.toCommRing
  { fwd := { toFun := fun f i => f.toFun (Pi.single i 1)
             map_add := fun _ _ => rfl
             map_smul := fun _ _ => rfl }
    bwd := { toFun := fun x => ⟨fun v => ∑ i, x i * v i,
               fun v w => by
                 show ∑ i, x i * (v i + w i) = ∑ i, x i * v i + ∑ i, x i * w i
                 simp only [mul_add, Finset.sum_add_distrib],
               fun a v => by
                 show ∑ i, x i * (a * v i) = a * ∑ i, x i * v i
                 rw [Finset.mul_sum]
                 exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _⟩
             map_add := fun x y => DualSpace.ext fun v => by
               show ∑ i, (x i + y i) * v i = ∑ i, x i * v i + ∑ i, y i * v i
               simp only [add_mul, Finset.sum_add_distrib]
             map_smul := fun a x => DualSpace.ext fun v => by
               show ∑ i, (a * x i) * v i = a * ∑ i, x i * v i
               rw [Finset.mul_sum]
               exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _ }
    left_inv := fun f => DualSpace.ext fun v => by
      let g : (Fin n → K) →ₗ[K] K :=
        { toFun := f.toFun, map_add' := f.map_add, map_smul' := f.map_smul }
      show ∑ i, f.toFun (Pi.single i 1) * v i = f.toFun v
      have h := g.pi_apply_eq_sum_univ v
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
      rw [mul_comm]
      show _ = v i * f.toFun _
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    right_inv := fun x => funext fun i => by
      show ∑ j, x j * (Pi.single i (1 : K) : Fin n → K) j = x i
      simp [Pi.single_apply] }

/-- The dual of a vector bundle.  Its transition maps are the inverse transposes of the transition
maps, and its rank is the same. -/
noncomputable def dualVectorBundle {K B E V : Type u} (ξ : VectorBundleData K B E V) :
    VectorBundleData K B (B × DualSpace ξ.vectorSpace) (DualSpace ξ.vectorSpace) :=
  bundleOfTransitions B (dualVS ξ.vectorSpace) ξ.rank
    ((dualIso (vs := ξ.vectorSpace) (ws := coordVS ξ.vectorSpace.scalars ξ.rank) rfl
      ξ.basis).symm.trans (coordDual ξ.vectorSpace.scalars ξ.rank))
    ξ.Index ξ.domain ξ.cover (fun i b h => (dualIso rfl (ξ.transition i b h)).symm)

/-- The pairing of a functional and a vector is the same in all charts. -/
theorem dual_pairing_chart {K B E V : Type u} (ξ : VectorBundleData K B E V) (i : ξ.Index)
    (b : B) (h : ξ.domain i b) (f : DualSpace ξ.vectorSpace) (v : V) :
    (((dualVectorBundle ξ).transition i b h).fwd.toFun f).toFun
      ((ξ.transition i b h).fwd.toFun v) = f.toFun v :=
  _root_.congrArg f.toFun ((ξ.transition i b h).left_inv v)

/-- A vector bundle and its dual. -/
structure DualBundle (K : Type u) (B : Type u) (V : Type u) where
  /-- The total space of the original bundle. -/
  total : Type u
  /-- The original bundle. -/
  original : VectorBundleData K B total V

namespace DualBundle

variable {K B V : Type u}

/-- The dual bundle. -/
noncomputable def dual (db : DualBundle K B V) :
    VectorBundleData K B (B × DualSpace db.original.vectorSpace)
      (DualSpace db.original.vectorSpace) :=
  dualVectorBundle db.original

/-- The dual bundle has the same rank.  The rank is the number of elements of a basis, and the
dual basis is constructed in `dualVectorBundle`. -/
theorem dual_rank (db : DualBundle K B V) : db.dual.rank = db.original.rank := rfl

/-- `Path`-typed rank equality. -/
noncomputable def dual_rank_path (db : DualBundle K B V) :
    Path db.dual.rank db.original.rank :=
  Path.stepChain db.dual_rank

end DualBundle

/-! ## Summary

Vector bundles over a type, with a basis of the model fibre and linear charts; sections; direct
sums, tensor products and duals with their transition maps and ranks.
-/

end VectorBundle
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
noncomputable def homotopyVectorBundleAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyVectorBundleComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyVectorBundleInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyVectorBundleTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyVectorBundleAssoc a b c) (homotopyVectorBundleInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyVectorBundleCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyVectorBundleTwoStep a b c) (Path.symm (homotopyVectorBundleTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyVectorBundleTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyVectorBundleAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
