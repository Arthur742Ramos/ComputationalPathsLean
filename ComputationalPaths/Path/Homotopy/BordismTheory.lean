/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.StableHomotopy
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.UnitInterval

/-!
# Bordism Theory

A bordism-theory interface for computational paths:
- manifolds and manifolds with boundary, as spaces with a dimension
- classes of manifolds closed under cylinders, gluing and disjoint union
- the bordism relation, bordism groups, and disjoint union operations
- oriented and unoriented bordism
- Thom spectrum data
- Path witnesses for dimensions and invariants

A bare space does not say whether it is a manifold, and without that condition any two
spaces would be bordant.  So the bordism relation is taken over a `ManifoldClass`, which
says which spaces count as closed manifolds and as compact manifolds with boundary.  A
bordism from `M` to `N` is a compact `W` in the class whose boundary is `M ⊔ N`.  For
compact topological manifolds the closure conditions of a `ManifoldClass` are standard
(gluing uses collars); that is not proved here.  Smooth structures are not recorded.

The example `finitePoints` is the case of finite sets of points, where a compact
1-manifold is known through its boundary: an even number of points.  There two sets are
bordant exactly when their sizes have the same parity (`finitePoints_bordant_iff`), and the
class of a point is a nonzero element of order two (`pointClass_ne_zero`).  With signs on the
points, two sets are oriented bordant exactly when they have the same number of points
counted with sign (`finitePoints_orientedBordant_iff`).

## Key Results

- `Manifold`, `ManifoldWithBoundary`, `ManifoldClass`: manifold data
- `Bordism`, `BordismClass`, `BordismGroup`: bordism relation and groups
- `bordismRefl`, `bordismSymm`, `bordismTrans`: equivalence relation structure
- `bordismClassDisjointUnion`: disjoint union, the addition of `BordismGroup`
- `BordismGroup.mk_eq_iff`: classes agree exactly when the manifolds are bordant
- `OrientedBordismClass`, `OrientedBordismGroup`: oriented bordism
- `ThomData`, `PontrjaginThom`: Thom spectrum interface

## References

- Milnor & Stasheff, *Characteristic Classes*
- Stong, *Notes on Cobordism Theory*
- Thom, *Quelques propriétés globales des variétés différentiables*

All proofs are complete.
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace BordismTheory

universe u

/-! ## Abstract Manifold Data -/

/-- Abstract manifold data: a space with a dimension. -/
structure Manifold where
  carrier : Type u
  [top : TopologicalSpace carrier]
  dim : Nat

attribute [instance] Manifold.top

/-- Manifold with boundary (skeleton): a space, its boundary, and a dimension. -/
structure ManifoldWithBoundary where
  carrier : Type u
  [top : TopologicalSpace carrier]
  boundary : Type u
  [boundaryTop : TopologicalSpace boundary]
  inclusion : boundary → carrier
  inclusion_continuous : Continuous inclusion
  dim : Nat

attribute [instance] ManifoldWithBoundary.top ManifoldWithBoundary.boundaryTop

/-! ## Cylinders, gluing and disjoint unions -/

/-- The cylinder `M × [0, 1]`, with boundary two copies of `M`. -/
noncomputable def cylinder (M : Manifold.{u}) : ManifoldWithBoundary.{u} where
  carrier := M.carrier × unitInterval
  boundary := M.carrier ⊕ M.carrier
  inclusion := Sum.elim (fun x => (x, 0)) (fun x => (x, 1))
  inclusion_continuous :=
    (continuous_id.prodMk continuous_const).sumElim (continuous_id.prodMk continuous_const)
  dim := M.dim + 1

section Glue

variable {M N P : Manifold.{u}} (W₁ W₂ : ManifoldWithBoundary.{u})
    (e₁ : W₁.boundary ≃ₜ M.carrier ⊕ N.carrier) (e₂ : W₂.boundary ≃ₜ N.carrier ⊕ P.carrier)

/-- The points that gluing along `N` identifies. -/
inductive GlueRel : W₁.carrier ⊕ W₂.carrier → W₁.carrier ⊕ W₂.carrier → Prop
  | glue (x : N.carrier) :
      GlueRel (.inl (W₁.inclusion (e₁.symm (.inr x)))) (.inr (W₂.inclusion (e₂.symm (.inl x))))

/-- Gluing `W₁` and `W₂` along the common part `N` of their boundaries.  The boundary of
the result is `M ⊔ P`. -/
def glue : ManifoldWithBoundary.{u} where
  carrier := Quot (GlueRel W₁ W₂ e₁ e₂)
  boundary := M.carrier ⊕ P.carrier
  inclusion := Sum.elim
    (fun x => Quot.mk _ (.inl (W₁.inclusion (e₁.symm (.inl x)))))
    (fun x => Quot.mk _ (.inr (W₂.inclusion (e₂.symm (.inr x)))))
  inclusion_continuous := by
    refine Continuous.sumElim ?_ ?_
    · exact continuous_quot_mk.comp (continuous_inl.comp
        (W₁.inclusion_continuous.comp (e₁.symm.continuous.comp continuous_inl)))
    · exact continuous_quot_mk.comp (continuous_inr.comp
        (W₂.inclusion_continuous.comp (e₂.symm.continuous.comp continuous_inr)))
  dim := W₁.dim

/-- The two copies of a point of `N` agree after gluing. -/
theorem glue_sound (x : N.carrier) :
    (Quot.mk _ (.inl (W₁.inclusion (e₁.symm (.inr x)))) : (glue W₁ W₂ e₁ e₂).carrier) =
      Quot.mk _ (.inr (W₂.inclusion (e₂.symm (.inl x)))) :=
  Quot.sound (.glue x)

end Glue

/-- Disjoint union of manifolds with boundary. -/
def disjointUnionWithBoundary (W₁ W₂ : ManifoldWithBoundary.{u}) :
    ManifoldWithBoundary.{u} where
  carrier := W₁.carrier ⊕ W₂.carrier
  boundary := W₁.boundary ⊕ W₂.boundary
  inclusion := Sum.map W₁.inclusion W₂.inclusion
  inclusion_continuous := W₁.inclusion_continuous.sumMap W₂.inclusion_continuous
  dim := W₁.dim

/-- Disjoint union of manifolds. -/
noncomputable def manifoldDisjointUnion (M N : Manifold.{u}) (_h : M.dim = N.dim) :
    Manifold.{u} where
  carrier := M.carrier ⊕ N.carrier
  dim := M.dim

/-- The empty manifold in dimension n. -/
noncomputable def emptyManifold (n : Nat) : Manifold.{u} where
  carrier := PEmpty
  dim := n

/-- Which spaces count as closed manifolds and as compact manifolds with boundary.  The
conditions are the ones that make bordism an equivalence relation compatible with disjoint
union. -/
structure ManifoldClass where
  /-- The closed manifolds. -/
  closed : Manifold.{u} → Prop
  /-- The compact manifolds with boundary. -/
  compact : ManifoldWithBoundary.{u} → Prop
  /-- Empty manifolds are closed. -/
  empty_closed : ∀ n, closed (emptyManifold n)
  /-- A disjoint union of closed manifolds of the same dimension is closed. -/
  sum_closed : ∀ {M N : Manifold.{u}} (h : M.dim = N.dim), closed M → closed N →
    closed (manifoldDisjointUnion M N h)
  /-- The cylinder of a closed manifold is compact. -/
  cylinder_compact : ∀ {M : Manifold.{u}}, closed M → compact (cylinder M)
  /-- Compact manifolds can be glued along a common part of their boundaries. -/
  glue_compact : ∀ {M N P : Manifold.{u}} {W₁ W₂ : ManifoldWithBoundary.{u}}
    (e₁ : W₁.boundary ≃ₜ M.carrier ⊕ N.carrier) (e₂ : W₂.boundary ≃ₜ N.carrier ⊕ P.carrier),
    W₁.dim = W₂.dim → compact W₁ → compact W₂ → compact (glue W₁ W₂ e₁ e₂)
  /-- A disjoint union of compact manifolds of the same dimension is compact. -/
  sum_compact : ∀ {W₁ W₂ : ManifoldWithBoundary.{u}}, W₁.dim = W₂.dim →
    compact W₁ → compact W₂ → compact (disjointUnionWithBoundary W₁ W₂)

/-- A closed manifold of the class `𝒢`. -/
structure ClosedManifold (𝒢 : ManifoldClass.{u}) extends Manifold.{u} where
  /-- It is one of the closed manifolds of the class. -/
  closed : 𝒢.closed toManifold

/-- The dimension of a closed manifold. -/
noncomputable def ClosedManifold.dimension {𝒢 : ManifoldClass.{u}} (M : ClosedManifold 𝒢) : Nat :=
  M.dim

/-! ## Bordism Data -/

/-- A bordism between manifolds of the same dimension: a compact manifold of the class
`𝒢`, one dimension higher, whose boundary is `M ⊔ N`. -/
structure Bordism (𝒢 : ManifoldClass.{u}) (M N : Manifold.{u}) where
  cobordism : ManifoldWithBoundary.{u}
  compact : 𝒢.compact cobordism
  boundaryHomeo : cobordism.boundary ≃ₜ M.carrier ⊕ N.carrier
  dim_eq : M.dim = N.dim
  cobordism_dim : cobordism.dim = M.dim + 1

variable {𝒢 : ManifoldClass.{u}}

/-- Homeomorphic closed manifolds are bordant, by the cylinder. -/
noncomputable def bordismOfHomeo {M N : Manifold.{u}} (hM : 𝒢.closed M)
    (e : M.carrier ≃ₜ N.carrier) (h : M.dim = N.dim) : Bordism 𝒢 M N where
  cobordism := cylinder M
  compact := 𝒢.cylinder_compact hM
  boundaryHomeo := (Homeomorph.refl M.carrier).sumCongr e
  dim_eq := h
  cobordism_dim := rfl

/-- Reflexive bordism: every closed manifold is bordant to itself via the cylinder. -/
noncomputable def bordismRefl (M : Manifold.{u}) (hM : 𝒢.closed M) : Bordism 𝒢 M M :=
  bordismOfHomeo hM (Homeomorph.refl M.carrier) rfl

/-- Symmetric bordism: if M is bordant to N, then N is bordant to M. -/
noncomputable def bordismSymm {M N : Manifold.{u}} (b : Bordism 𝒢 M N) : Bordism 𝒢 N M where
  cobordism := b.cobordism
  compact := b.compact
  boundaryHomeo := b.boundaryHomeo.trans (Homeomorph.sumComm _ _)
  dim_eq := b.dim_eq.symm
  cobordism_dim := by rw [b.cobordism_dim, b.dim_eq]

/-- Transitive bordism: if M~N and N~P then M~P by gluing cobordisms along N. -/
noncomputable def bordismTrans {M N P : Manifold.{u}}
    (b₁ : Bordism 𝒢 M N) (b₂ : Bordism 𝒢 N P) : Bordism 𝒢 M P where
  cobordism := glue b₁.cobordism b₂.cobordism b₁.boundaryHomeo b₂.boundaryHomeo
  compact := 𝒢.glue_compact _ _
    (by rw [b₁.cobordism_dim, b₂.cobordism_dim, b₁.dim_eq]) b₁.compact b₂.compact
  boundaryHomeo := Homeomorph.refl _
  dim_eq := b₁.dim_eq.trans b₂.dim_eq
  cobordism_dim := b₁.cobordism_dim

/-! ## Bordism Classes and Groups -/

/-- Representatives of bordism classes in fixed dimension. -/
structure BordismClass (n : Nat) where
  representative : Manifold.{u}
  dim_eq : representative.dim = n

/-- Bordism relation on classes. -/
noncomputable def bordismRel (𝒢 : ManifoldClass.{u}) (n : Nat) :
    BordismClass.{u} n → BordismClass.{u} n → Prop :=
  fun c₁ c₂ => Nonempty (Bordism 𝒢 c₁.representative c₂.representative)

/-- The closed manifolds of dimension `n` in the class `𝒢`. -/
def ClosedClass (𝒢 : ManifoldClass.{u}) (n : Nat) : Type (u + 1) :=
  { c : BordismClass.{u} n // 𝒢.closed c.representative }

/-- The n-th bordism group Ω_n: closed manifolds up to bordism.  Its addition is
disjoint union (`BordismGroup.instAddCommGroup`). -/
def BordismGroup (𝒢 : ManifoldClass.{u}) (n : Nat) : Type (u + 1) :=
  Quot fun c₁ c₂ : ClosedClass 𝒢 n => bordismRel 𝒢 n c₁.1 c₂.1

/-- The bordism relation is reflexive on closed manifolds. -/
theorem bordismRel_refl {n : Nat} (c : BordismClass.{u} n) (hc : 𝒢.closed c.representative) :
    bordismRel 𝒢 n c c :=
  ⟨bordismRefl c.representative hc⟩

/-- The bordism relation is symmetric. -/
theorem bordismRel_symm {n : Nat} {c₁ c₂ : BordismClass.{u} n}
    (h : bordismRel 𝒢 n c₁ c₂) : bordismRel 𝒢 n c₂ c₁ :=
  h.elim fun b => ⟨bordismSymm b⟩

/-- The bordism relation is transitive. -/
theorem bordismRel_trans {n : Nat} {c₁ c₂ c₃ : BordismClass.{u} n}
    (h₁ : bordismRel 𝒢 n c₁ c₂) (h₂ : bordismRel 𝒢 n c₂ c₃) :
    bordismRel 𝒢 n c₁ c₃ :=
  h₁.elim fun b₁ => h₂.elim fun b₂ => ⟨bordismTrans b₁ b₂⟩

/-! ## Disjoint Union Operation -/

/-- Disjoint union of bordism classes. -/
noncomputable def bordismClassDisjointUnion {n : Nat}
    (c₁ c₂ : BordismClass.{u} n) : BordismClass.{u} n where
  representative := manifoldDisjointUnion c₁.representative c₂.representative
      (by rw [c₁.dim_eq, c₂.dim_eq])
  dim_eq := c₁.dim_eq

/-- Path witness: disjoint union preserves dimension. -/
noncomputable def disjointUnion_dim_path {n : Nat} (c₁ c₂ : BordismClass.{u} n) :
    Path (bordismClassDisjointUnion c₁ c₂).representative.dim n :=
  Path.stepChain c₁.dim_eq

/-- A disjoint union of closed classes is closed. -/
theorem disjointUnion_closed {n : Nat} {c₁ c₂ : BordismClass.{u} n}
    (h₁ : 𝒢.closed c₁.representative) (h₂ : 𝒢.closed c₂.representative) :
    𝒢.closed (bordismClassDisjointUnion c₁ c₂).representative :=
  𝒢.sum_closed (c₁.dim_eq.trans c₂.dim_eq.symm) h₁ h₂

/-- Bordant manifolds have bordant disjoint unions. -/
theorem disjointUnion_congr {n : Nat} {c₁ c₂ d₁ d₂ : BordismClass.{u} n}
    (h : bordismRel 𝒢 n c₁ d₁) (h' : bordismRel 𝒢 n c₂ d₂) :
    bordismRel 𝒢 n (bordismClassDisjointUnion c₁ c₂) (bordismClassDisjointUnion d₁ d₂) := by
  obtain ⟨b⟩ := h
  obtain ⟨b'⟩ := h'
  have hd : b.cobordism.dim = b'.cobordism.dim := by
    rw [b.cobordism_dim, b'.cobordism_dim, c₁.dim_eq, c₂.dim_eq]
  exact ⟨{
    cobordism := disjointUnionWithBoundary b.cobordism b'.cobordism
    compact := 𝒢.sum_compact hd b.compact b'.compact
    boundaryHomeo := (b.boundaryHomeo.sumCongr b'.boundaryHomeo).trans
      (Homeomorph.sumSumSumComm _ _ _ _)
    dim_eq := b.dim_eq
    cobordism_dim := b.cobordism_dim }⟩

/-- Disjoint union is commutative up to bordism. -/
theorem disjointUnion_comm {n : Nat} (c₁ c₂ : BordismClass.{u} n)
    (h₁ : 𝒢.closed c₁.representative) (h₂ : 𝒢.closed c₂.representative) :
    bordismRel 𝒢 n
      (bordismClassDisjointUnion c₁ c₂)
      (bordismClassDisjointUnion c₂ c₁) :=
  ⟨bordismOfHomeo (disjointUnion_closed h₁ h₂) (Homeomorph.sumComm _ _)
    (c₁.dim_eq.trans c₂.dim_eq.symm)⟩

/-- Disjoint union is associative up to bordism. -/
theorem disjointUnion_assoc {n : Nat} (c₁ c₂ c₃ : BordismClass.{u} n)
    (h₁ : 𝒢.closed c₁.representative) (h₂ : 𝒢.closed c₂.representative)
    (h₃ : 𝒢.closed c₃.representative) :
    bordismRel 𝒢 n
      (bordismClassDisjointUnion (bordismClassDisjointUnion c₁ c₂) c₃)
      (bordismClassDisjointUnion c₁ (bordismClassDisjointUnion c₂ c₃)) :=
  ⟨bordismOfHomeo (disjointUnion_closed (disjointUnion_closed h₁ h₂) h₃)
    (Homeomorph.sumAssoc _ _ _) rfl⟩

/-! ## Empty Manifold (Zero Element) -/

/-- The bordism class of the empty manifold. -/
noncomputable def emptyBordismClass (n : Nat) : BordismClass.{u} n where
  representative := emptyManifold n
  dim_eq := rfl

instance (n : Nat) : IsEmpty (emptyBordismClass.{u} n).representative.carrier :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Disjoint union with the empty manifold is bordant to the original. -/
theorem disjointUnion_empty_right {n : Nat} (c : BordismClass.{u} n)
    (hc : 𝒢.closed c.representative) :
    bordismRel 𝒢 n
      (bordismClassDisjointUnion c (emptyBordismClass n))
      c :=
  ⟨bordismOfHomeo (disjointUnion_closed hc (𝒢.empty_closed n))
    (Homeomorph.sumEmpty _ _) rfl⟩

/-- Two copies of a closed manifold bound the cylinder. -/
theorem disjointUnion_self {n : Nat} (c : BordismClass.{u} n)
    (hc : 𝒢.closed c.representative) :
    bordismRel 𝒢 n (bordismClassDisjointUnion c c) (emptyBordismClass n) :=
  ⟨{ cobordism := cylinder c.representative
     compact := 𝒢.cylinder_compact hc
     boundaryHomeo := (Homeomorph.sumEmpty _ _).symm
     dim_eq := c.dim_eq
     cobordism_dim := rfl }⟩

namespace BordismGroup

variable {n : Nat}

/-- The class of a closed manifold. -/
def mk (c : BordismClass.{u} n) (hc : 𝒢.closed c.representative) : BordismGroup 𝒢 n :=
  Quot.mk _ ⟨c, hc⟩

/-- Two closed manifolds have the same class exactly when they are bordant. -/
theorem mk_eq_iff {c₁ c₂ : BordismClass.{u} n} (h₁ : 𝒢.closed c₁.representative)
    (h₂ : 𝒢.closed c₂.representative) :
    mk c₁ h₁ = mk c₂ h₂ ↔ bordismRel 𝒢 n c₁ c₂ := by
  have he : Equivalence fun c₁ c₂ : ClosedClass 𝒢 n => bordismRel 𝒢 n c₁.1 c₂.1 :=
    ⟨fun c => bordismRel_refl c.1 c.2, bordismRel_symm, bordismRel_trans⟩
  exact ⟨fun h => he.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Addition of classes: disjoint union. -/
noncomputable def add : BordismGroup 𝒢 n → BordismGroup 𝒢 n → BordismGroup 𝒢 n :=
  Quot.map₂ (fun c₁ c₂ => ⟨bordismClassDisjointUnion c₁.1 c₂.1, disjointUnion_closed c₁.2 c₂.2⟩)
    (fun c₁ _ _ h => disjointUnion_congr (bordismRel_refl c₁.1 c₁.2) h)
    (fun _ _ c₂ h => disjointUnion_congr h (bordismRel_refl c₂.1 c₂.2))

noncomputable instance : Zero (BordismGroup 𝒢 n) :=
  ⟨mk (emptyBordismClass n) (𝒢.empty_closed n)⟩

noncomputable instance : Add (BordismGroup 𝒢 n) := ⟨add⟩

noncomputable instance : Neg (BordismGroup 𝒢 n) := ⟨id⟩

/-- The bordism group.  Every element is its own inverse. -/
noncomputable instance instAddCommGroup : AddCommGroup (BordismGroup 𝒢 n) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quot.sound (disjointUnion_assoc a.1 b.1 c.1 a.2 b.2 c.2)
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quot.sound (disjointUnion_comm a.1 b.1 a.2 b.2)
  add_zero := by
    rintro ⟨a⟩
    exact Quot.sound (disjointUnion_empty_right a.1 a.2)
  zero_add := by
    rintro ⟨a⟩
    exact Quot.sound (bordismRel_trans
      (disjointUnion_comm _ a.1 (𝒢.empty_closed n) a.2) (disjointUnion_empty_right a.1 a.2))
  neg_add_cancel := by
    rintro ⟨a⟩
    exact Quot.sound (disjointUnion_self a.1 a.2)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Every element of an unoriented bordism group has order at most two. -/
noncomputable def add_self_path (x : BordismGroup 𝒢 n) : Path (x + x) 0 :=
  Path.stepChain (neg_add_cancel x)

end BordismGroup

/-! ## Oriented Bordism -/

/-- What the orientations of a manifold are, and which of them a compact manifold induces on
its boundary.  A manifold with no orientations is not orientable. -/
structure OrientedClass where
  /-- The orientations of a manifold. -/
  Orientation : Manifold.{u} → Type u
  /-- The opposite orientation. -/
  opposite : ∀ {M : Manifold.{u}}, Orientation M → Orientation M
  /-- Reversing twice changes nothing. -/
  opposite_opposite : ∀ {M : Manifold.{u}} (o : Orientation M), opposite (opposite o) = o
  /-- `bounds W e o o'` says that `W` has an orientation whose boundary orientation is
  carried by `e` to `o` on `M` and to `o'` on `N`. -/
  bounds : ∀ {M N : Manifold.{u}} (W : ManifoldWithBoundary.{u}),
    (W.boundary ≃ₜ M.carrier ⊕ N.carrier) → Orientation M → Orientation N → Prop

/-- A manifold with an orientation. -/
structure OrientedManifold (𝒪 : OrientedClass.{u}) extends Manifold.{u} where
  /-- The orientation. -/
  orientation : 𝒪.Orientation toManifold

/-- Oriented bordism data: the oriented boundary of the cobordism is `M` with its
orientation and `N` with the opposite one. -/
structure OrientedBordism (𝒢 : ManifoldClass.{u}) {𝒪 : OrientedClass.{u}}
    (M N : OrientedManifold 𝒪) extends Bordism 𝒢 M.toManifold N.toManifold where
  /-- The boundary orientation is that of `M` and the opposite of that of `N`. -/
  oriented : 𝒪.bounds cobordism boundaryHomeo M.orientation (𝒪.opposite N.orientation)

/-- Representatives of oriented bordism classes. -/
structure OrientedBordismClass (𝒪 : OrientedClass.{u}) (n : Nat) where
  representative : OrientedManifold 𝒪
  dim_eq : representative.dim = n

/-- Oriented bordism relation. -/
noncomputable def orientedBordismRel (𝒢 : ManifoldClass.{u}) (𝒪 : OrientedClass.{u}) (n : Nat) :
    OrientedBordismClass 𝒪 n → OrientedBordismClass 𝒪 n → Prop :=
  fun c₁ c₂ => Nonempty (OrientedBordism 𝒢 c₁.representative c₂.representative)

/-- The underlying type of the oriented bordism group: closed oriented manifolds up to the
equivalence relation generated by oriented bordism.  Its addition is not defined here. -/
def OrientedBordismGroup (𝒢 : ManifoldClass.{u}) (𝒪 : OrientedClass.{u}) (n : Nat) :
    Type (u + 1) :=
  Quot fun c₁ c₂ : { c : OrientedBordismClass 𝒪 n // 𝒢.closed c.representative.toManifold } =>
    orientedBordismRel 𝒢 𝒪 n c₁.1 c₂.1

/-! ## Thom Spectrum -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Thom spectrum data skeleton. -/
structure ThomData.{u_1} where
  spectrum : StableHomotopy.Spectrum.{u_1}
  stableGroups : Nat → Type u

/-- Pontrjagin–Thom data skeleton: a map from the bordism group to the stable group.  That
it is an isomorphism, as the Pontrjagin–Thom theorem says, is not part of the data. -/
structure PontrjaginThom.{u_1} (𝒢 : ManifoldClass.{u}) (n : Nat) where
  thom : ThomData.{u, u_1}
  ptMap : BordismGroup.{u} 𝒢 n → thom.stableGroups n

/-! ## Products -/

/-- Cartesian product of manifolds. -/
noncomputable def manifoldProduct (M : Manifold.{u}) (N : Manifold.{u}) :
    Manifold.{u} where
  carrier := M.carrier × N.carrier
  dim := M.dim + N.dim

/-- Product of bordism classes. -/
noncomputable def bordismClassProduct {m n : Nat}
    (c₁ : BordismClass.{u} m) (c₂ : BordismClass.{u} n) :
    BordismClass.{u} (m + n) where
  representative := manifoldProduct c₁.representative c₂.representative
  dim_eq := by
    simp [manifoldProduct]
    rw [c₁.dim_eq, c₂.dim_eq]

/-- Path witness: product preserves dimension sum. -/
noncomputable def product_dim_path {m n : Nat}
    (c₁ : BordismClass.{u} m) (c₂ : BordismClass.{u} n) :
    Path
      (bordismClassProduct c₁ c₂).representative.dim
      (m + n) :=
  Path.stepChain (bordismClassProduct c₁ c₂).dim_eq

/-- The point, as a manifold of dimension zero. -/
noncomputable def bordismClassPoint : BordismClass.{u} 0 where
  representative := { carrier := PUnit, dim := 0 }
  dim_eq := rfl

/-- Product with point preserves dimension. -/
theorem product_point_dim {n : Nat} (c : BordismClass.{u} n) :
    (bordismClassProduct bordismClassPoint c).representative.dim = n := by
  simp [bordismClassProduct, manifoldProduct, bordismClassPoint, c.dim_eq]

/-! ## Bordism Invariants -/

/-- An abstract bordism invariant is a function on bordism classes
    that respects the bordism relation. -/
structure BordismInvariant (𝒢 : ManifoldClass.{u}) (n : Nat) {R : Type} where
  /-- The invariant function. -/
  val : BordismClass.{u} n → R
  /-- Invariance: bordant manifolds have the same invariant value. -/
  invariant : ∀ c₁ c₂ : BordismClass.{u} n,
    bordismRel 𝒢 n c₁ c₂ → val c₁ = val c₂

/-- A bordism invariant factors through the bordism group. -/
noncomputable def BordismInvariant.factor {n : Nat} {R : Type}
    (inv : BordismInvariant.{u} 𝒢 n (R := R)) : BordismGroup.{u} 𝒢 n → R :=
  Quot.lift (fun c => inv.val c.1) (fun c₁ c₂ h => inv.invariant c₁.1 c₂.1 h)

/-- The dimension is trivially a bordism invariant
    (all classes in Ω_n have dimension n). -/
noncomputable def dimensionInvariant (𝒢 : ManifoldClass.{u}) (n : Nat) :
    BordismInvariant.{u} 𝒢 n (R := Nat) where
  val := fun c => c.representative.dim
  invariant := fun c₁ c₂ _ => by rw [c₁.dim_eq, c₂.dim_eq]

/-- Path witness: dimension invariant is constant on classes. -/
noncomputable def dimension_constant_path (𝒢 : ManifoldClass.{u}) {n : Nat}
    (c : BordismClass.{u} n) :
    Path ((dimensionInvariant.{u} 𝒢 n).val c) n :=
  Path.stepChain c.dim_eq

/-! ## Euler Characteristic as Invariant -/

/-- Abstract Euler characteristic data. -/
structure EulerChar (M : Manifold.{u}) where
  /-- The Euler characteristic value. -/
  chi : Int

/-- The parity of the Euler characteristic is a bordism invariant (abstract version).  The
Euler characteristic itself is not: two points bound an arc, but their Euler characteristic
is 2. -/
structure EulerCharBordismInvariant (𝒢 : ManifoldClass.{u}) (n : Nat) where
  /-- The Euler characteristic for each class. -/
  chi : BordismClass.{u} n → Int
  /-- Additivity under disjoint union of closed manifolds. -/
  additive : ∀ c₁ c₂ : BordismClass.{u} n, 𝒢.closed c₁.representative →
    𝒢.closed c₂.representative →
    chi (bordismClassDisjointUnion c₁ c₂) = chi c₁ + chi c₂
  /-- Bordant manifolds have Euler characteristics of the same parity. -/
  parity : ∀ c₁ c₂ : BordismClass.{u} n, bordismRel 𝒢 n c₁ c₂ →
    Path (chi c₁ % 2) (chi c₂ % 2)

/-! ## Path Coherence -/

/-- Path witness for reflexive bordism dimension. -/
noncomputable def bordismRefl_dim_path (M : Manifold.{u}) (hM : 𝒢.closed M) :
    Path (bordismRefl M hM).cobordism.dim (M.dim + 1) :=
  Path.refl _

/-- Path witness for bordism symmetry preserving cobordism dimension. -/
noncomputable def bordismSymm_dim_path {M N : Manifold.{u}} (b : Bordism 𝒢 M N) :
    Path (bordismSymm b).cobordism.dim b.cobordism.dim :=
  Path.refl _

/-- Path witness for transitivity cobordism dimension. -/
noncomputable def bordismTrans_dim_path {M N P : Manifold.{u}}
    (b₁ : Bordism 𝒢 M N) (b₂ : Bordism 𝒢 N P) :
    Path (bordismTrans b₁ b₂).cobordism.dim (M.dim + 1) :=
  Path.stepChain b₁.cobordism_dim

/-- Path witness for empty manifold dimension. -/
noncomputable def emptyManifold_dim_path (n : Nat) :
    Path (emptyManifold.{u} n).dim n :=
  Path.refl _

/-- Path witness for product dimension formula. -/
noncomputable def manifoldProduct_dim_path (M N : Manifold.{u}) :
    Path (manifoldProduct M N).dim (M.dim + N.dim) :=
  Path.refl _

/-! ## Finite sets of points -/

section FinitePoints

/-- Finite discrete spaces, in dimension 0.  A compact manifold of dimension 1 is a finite
union of arcs and circles, so it is known here through its boundary: a finite discrete
space with an even number of points.  In every other dimension only
empty boundaries and empty closed manifolds occur. -/
def finitePoints : ManifoldClass.{u} where
  closed := fun M => Finite M.carrier ∧ DiscreteTopology M.carrier ∧
    (M.dim = 0 ∨ IsEmpty M.carrier)
  compact := fun W => Finite W.boundary ∧ Even (Nat.card W.boundary) ∧
    DiscreteTopology W.boundary ∧ (W.dim = 1 ∨ IsEmpty W.boundary)
  empty_closed := fun _ =>
    ⟨inferInstanceAs (Finite PEmpty), inferInstanceAs (DiscreteTopology PEmpty),
      Or.inr (inferInstanceAs (IsEmpty PEmpty))⟩
  sum_closed := by
    rintro M N h ⟨hM, tM, hM'⟩ ⟨hN, tN, hN'⟩
    refine ⟨inferInstanceAs (Finite (M.carrier ⊕ N.carrier)),
      inferInstanceAs (DiscreteTopology (M.carrier ⊕ N.carrier)), ?_⟩
    rcases hM' with h0 | hM'
    · exact Or.inl h0
    rcases hN' with h0 | hN'
    · exact Or.inl (h.trans h0)
    · exact Or.inr (inferInstanceAs (IsEmpty (M.carrier ⊕ N.carrier)))
  cylinder_compact := by
    rintro M ⟨hM, tM, hM'⟩
    refine ⟨inferInstanceAs (Finite (M.carrier ⊕ M.carrier)), ?_,
      inferInstanceAs (DiscreteTopology (M.carrier ⊕ M.carrier)), ?_⟩
    · change Even (Nat.card (M.carrier ⊕ M.carrier))
      rw [Nat.card_sum]
      exact ⟨_, rfl⟩
    · rcases hM' with h0 | hM'
      · exact Or.inl (_root_.congrArg Nat.succ h0)
      · exact Or.inr (inferInstanceAs (IsEmpty (M.carrier ⊕ M.carrier)))
  glue_compact := by
    rintro M N P W₁ W₂ e₁ e₂ hd ⟨h₁, hc₁, t₁, hd₁⟩ ⟨h₂, hc₂, t₂, hd₂⟩
    have f₁ : Finite (M.carrier ⊕ N.carrier) := Finite.of_equiv _ e₁.toEquiv
    have f₂ : Finite (N.carrier ⊕ P.carrier) := Finite.of_equiv _ e₂.toEquiv
    have hM : Finite M.carrier := Finite.of_injective (Sum.inl (β := N.carrier)) Sum.inl_injective
    have hN : Finite N.carrier := Finite.of_injective (Sum.inr (α := M.carrier)) Sum.inr_injective
    have hP : Finite P.carrier := Finite.of_injective (Sum.inr (α := N.carrier)) Sum.inr_injective
    have tM : DiscreteTopology M.carrier :=
      (e₁.symm.isEmbedding.comp Topology.IsEmbedding.inl).discreteTopology
    have tP : DiscreteTopology P.carrier :=
      (e₂.symm.isEmbedding.comp Topology.IsEmbedding.inr).discreteTopology
    refine ⟨inferInstanceAs (Finite (M.carrier ⊕ P.carrier)), ?_,
      inferInstanceAs (DiscreteTopology (M.carrier ⊕ P.carrier)), ?_⟩
    · change Even (Nat.card (M.carrier ⊕ P.carrier))
      rw [Nat.card_congr e₁.toEquiv, Nat.card_sum] at hc₁
      rw [Nat.card_congr e₂.toEquiv, Nat.card_sum] at hc₂
      rw [Nat.card_sum]
      rw [Nat.even_iff] at *
      omega
    · rcases hd₁ with h | hd₁
      · exact Or.inl h
      rcases hd₂ with h | hd₂
      · exact Or.inl (hd.trans h)
      refine Or.inr ⟨?_⟩
      rintro (x | x)
      · exact hd₁.elim (e₁.symm (.inl x))
      · exact hd₂.elim (e₂.symm (.inr x))
  sum_compact := by
    rintro W₁ W₂ hd ⟨h₁, hc₁, t₁, hd₁⟩ ⟨h₂, hc₂, t₂, hd₂⟩
    refine ⟨inferInstanceAs (Finite (W₁.boundary ⊕ W₂.boundary)), ?_,
      inferInstanceAs (DiscreteTopology (W₁.boundary ⊕ W₂.boundary)), ?_⟩
    · change Even (Nat.card (W₁.boundary ⊕ W₂.boundary))
      rw [Nat.card_sum]
      exact hc₁.add hc₂
    · rcases hd₁ with h | hd₁
      · exact Or.inl h
      rcases hd₂ with h | hd₂
      · exact Or.inl (hd.trans h)
      exact Or.inr (inferInstanceAs (IsEmpty (W₁.boundary ⊕ W₂.boundary)))

/-- Two finite sets of points are bordant exactly when their sizes have the same parity. -/
theorem finitePoints_bordant_iff {c₁ c₂ : BordismClass.{u} 0}
    (h₁ : finitePoints.closed c₁.representative) (h₂ : finitePoints.closed c₂.representative) :
    bordismRel finitePoints 0 c₁ c₂ ↔
      Nat.card c₁.representative.carrier % 2 = Nat.card c₂.representative.carrier % 2 := by
  have f₁ := h₁.1
  have f₂ := h₂.1
  have t₁ := h₁.2.1
  have t₂ := h₂.2.1
  constructor
  · rintro ⟨b⟩
    have hc := b.compact.2.1
    rw [Nat.card_congr b.boundaryHomeo.toEquiv, Nat.card_sum, Nat.even_iff] at hc
    omega
  · intro h
    refine ⟨{
      cobordism := {
        carrier := c₁.representative.carrier ⊕ c₂.representative.carrier
        boundary := c₁.representative.carrier ⊕ c₂.representative.carrier
        inclusion := id
        inclusion_continuous := continuous_id
        dim := 1 }
      compact := ⟨inferInstanceAs (Finite (_ ⊕ _)), ?_,
        inferInstanceAs (DiscreteTopology (_ ⊕ _)), Or.inl rfl⟩
      boundaryHomeo := Homeomorph.refl _
      dim_eq := c₁.dim_eq.trans c₂.dim_eq.symm
      cobordism_dim := by rw [c₁.dim_eq] }⟩
    change Even (Nat.card (c₁.representative.carrier ⊕ c₂.representative.carrier))
    rw [Nat.card_sum, Nat.even_iff]
    omega

/-- A point is a closed manifold of this class. -/
theorem point_closed : finitePoints.closed bordismClassPoint.{u}.representative :=
  ⟨inferInstanceAs (Finite PUnit), inferInstanceAs (DiscreteTopology PUnit), Or.inl rfl⟩

/-- The class of a point. -/
noncomputable def pointClass : BordismGroup finitePoints.{u} 0 := .mk bordismClassPoint point_closed

/-- A point does not bound, so its class is not zero. -/
theorem pointClass_ne_zero : pointClass.{u} ≠ 0 := by
  intro h
  have hr := (BordismGroup.mk_eq_iff point_closed (finitePoints.empty_closed 0)).mp h
  rw [finitePoints_bordant_iff point_closed (finitePoints.empty_closed 0)] at hr
  have h₁ : Nat.card bordismClassPoint.{u}.representative.carrier = 1 :=
    Nat.card_unique (α := PUnit)
  have h₀ : Nat.card (emptyBordismClass.{u} 0).representative.carrier = 0 :=
    Nat.card_of_isEmpty
  rw [h₁, h₀] at hr
  exact absurd hr (by decide)

open Classical in
/-- In dimension 0 the Euler characteristic is the number of points. -/
noncomputable def finitePointsEuler : EulerCharBordismInvariant finitePoints.{u} 0 where
  chi := fun c => if Finite c.representative.carrier then
    (Nat.card c.representative.carrier : Int) else 0
  additive := by
    intro c₁ c₂ h₁ h₂
    have f₁ := h₁.1
    have f₂ := h₂.1
    have f : Finite (bordismClassDisjointUnion c₁ c₂).representative.carrier :=
      inferInstanceAs (Finite (_ ⊕ _))
    have hc : Nat.card (bordismClassDisjointUnion c₁ c₂).representative.carrier =
        Nat.card c₁.representative.carrier + Nat.card c₂.representative.carrier := Nat.card_sum
    rw [if_pos f, if_pos f₁, if_pos f₂, hc, Int.natCast_add]
  parity := fun c₁ c₂ h => Path.stepChain (by
    obtain ⟨b⟩ := h
    have f : Finite (c₁.representative.carrier ⊕ c₂.representative.carrier) :=
      have := b.compact.1
      Finite.of_equiv _ b.boundaryHomeo.toEquiv
    have f₁ : Finite c₁.representative.carrier :=
      Finite.of_injective _ (Sum.inl_injective (β := c₂.representative.carrier))
    have f₂ : Finite c₂.representative.carrier :=
      Finite.of_injective _ (Sum.inr_injective (α := c₁.representative.carrier))
    have hc := b.compact.2.1
    rw [Nat.card_congr b.boundaryHomeo.toEquiv, Nat.card_sum, Nat.even_iff] at hc
    rw [if_pos f₁, if_pos f₂]
    omega)

/-- The number of points with the sign `s`. -/
noncomputable def signCount {X : Type u} (o : X → Bool) (s : Bool) : Nat :=
  Nat.card { x // o x = s }

/-- Every point has one of the two signs. -/
theorem signCount_add {X : Type u} [Finite X] (o : X → Bool) :
    signCount o true + signCount o false = Nat.card X := by
  have e : { x // o x = true } ⊕ { x // o x = false } ≃ X :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by simp))).trans
      (Equiv.sumCompl fun x => o x = true)
  rw [signCount, signCount, ← Nat.card_sum, Nat.card_congr e]

/-- Reversing all signs exchanges the two numbers. -/
theorem signCount_not {X : Type u} (o : X → Bool) (s : Bool) :
    signCount (fun x => !o x) s = signCount o (!s) :=
  Nat.card_congr (Equiv.subtypeEquivRight (by cases s <;> simp))

/-- An orientation of a set of points is a sign at each point.  An arc has one positive and
one negative end, so the signs on the boundary of a compact oriented 1-manifold cancel. -/
def finitePointsOriented : OrientedClass.{u} where
  Orientation := fun M => M.carrier → Bool
  opposite := fun o x => !o x
  opposite_opposite := fun o => funext fun x => Bool.not_not (o x)
  bounds := fun _ _ o o' =>
    signCount o true + signCount o' true = signCount o false + signCount o' false

/-- The number of points counted with sign. -/
noncomputable def signedCount {n : Nat} (c : OrientedBordismClass finitePointsOriented.{u} n) :
    Int :=
  (signCount c.representative.orientation true : Int) -
    signCount c.representative.orientation false

/-- Two finite sets of signed points are oriented bordant exactly when they have the same
number of points counted with sign. -/
theorem finitePoints_orientedBordant_iff
    {c₁ c₂ : OrientedBordismClass finitePointsOriented.{u} 0}
    (h₁ : finitePoints.closed c₁.representative.toManifold)
    (h₂ : finitePoints.closed c₂.representative.toManifold) :
    orientedBordismRel finitePoints finitePointsOriented 0 c₁ c₂ ↔
      signedCount c₁ = signedCount c₂ := by
  have hp : signCount (finitePointsOriented.opposite c₂.representative.orientation) true =
      signCount c₂.representative.orientation false := signCount_not _ _
  have hn : signCount (finitePointsOriented.opposite c₂.representative.orientation) false =
      signCount c₂.representative.orientation true := signCount_not _ _
  constructor
  · rintro ⟨b⟩
    have h : signCount _ _ + signCount _ _ = signCount _ _ + signCount _ _ := b.oriented
    rw [hp, hn] at h
    unfold signedCount
    omega
  · intro h
    have f₁ := h₁.1
    have f₂ := h₂.1
    have hc₁ := signCount_add c₁.representative.orientation
    have hc₂ := signCount_add c₂.representative.orientation
    unfold signedCount at h
    obtain ⟨b⟩ := (finitePoints_bordant_iff
      (c₁ := ⟨c₁.representative.toManifold, c₁.dim_eq⟩)
      (c₂ := ⟨c₂.representative.toManifold, c₂.dim_eq⟩) h₁ h₂).mpr (by
        change Nat.card c₁.representative.carrier % 2 = Nat.card c₂.representative.carrier % 2
        omega)
    refine ⟨{ toBordism := b, oriented := ?_ }⟩
    change signCount _ _ + signCount _ _ = signCount _ _ + signCount _ _
    rw [hp, hn]
    omega

/-- A point with the given sign. -/
def signedPoint (s : Bool) : OrientedBordismClass finitePointsOriented.{u} 0 where
  representative := { carrier := PUnit, dim := 0, orientation := fun _ => s }
  dim_eq := rfl

/-- The positive point counts `1`. -/
theorem signedCount_positive : signedCount (signedPoint.{u} true) = 1 := by
  have h₁ : signCount (fun _ : PUnit.{u + 1} => true) true = 1 := by simp [signCount]
  have h₀ : signCount (fun _ : PUnit.{u + 1} => true) false = 0 := by simp [signCount]
  change (signCount (fun _ : PUnit.{u + 1} => true) true : Int) -
    signCount (fun _ : PUnit.{u + 1} => true) false = 1
  rw [h₁, h₀]
  rfl

/-- The negative point counts `-1`. -/
theorem signedCount_negative : signedCount (signedPoint.{u} false) = -1 := by
  have h₁ : signCount (fun _ : PUnit.{u + 1} => false) true = 0 := by simp [signCount]
  have h₀ : signCount (fun _ : PUnit.{u + 1} => false) false = 1 := by simp [signCount]
  change (signCount (fun _ : PUnit.{u + 1} => false) true : Int) -
    signCount (fun _ : PUnit.{u + 1} => false) false = -1
  rw [h₁, h₀]
  rfl

/-- The positive and the negative point are not oriented bordant, although the points
without signs are bordant. -/
theorem signedPoint_not_bordant :
    ¬ orientedBordismRel finitePoints finitePointsOriented 0
      (signedPoint.{u} true) (signedPoint false) := by
  rw [finitePoints_orientedBordant_iff point_closed point_closed, signedCount_positive,
    signedCount_negative]
  decide

/-- The class of a point with the given sign. -/
def signedPointClass (s : Bool) :
    OrientedBordismGroup finitePoints.{u} finitePointsOriented 0 :=
  Quot.mk _ ⟨signedPoint s, point_closed⟩

/-- The positive and the negative point have different oriented bordism classes. -/
theorem signedPointClass_ne : signedPointClass.{u} true ≠ signedPointClass false := by
  intro h
  have hc := _root_.congrArg (Quot.lift
    (fun c : { c : OrientedBordismClass finitePointsOriented.{u} 0 //
      finitePoints.closed c.representative.toManifold } => signedCount c.1)
    fun c₁ c₂ hr => (finitePoints_orientedBordant_iff c₁.2 c₂.2).mp hr) h
  change signedCount (signedPoint true) = signedCount (signedPoint false) at hc
  rw [signedCount_positive, signedCount_negative] at hc
  exact absurd hc (by decide)

end FinitePoints

end BordismTheory
end Homotopy
end Path
end ComputationalPaths
