/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.KanComplex
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Nerve-Realization Adjunction in the Computational Paths Framework

This module formalizes the nerve-realization adjunction between simplicial sets
and categories/spaces. The nerve functor N : Cat → sSet sends a category to its
simplicial set of composable chains of morphisms. Geometric realization |·|
goes in the other direction.

## Mathematical Background

### Nerve of a Category

For a category C, the nerve N(C) is the simplicial set where:
- N(C)_0 = objects of C
- N(C)_1 = morphisms of C
- N(C)_n = composable chains of n morphisms
- Face maps compose or drop morphisms
- Degeneracy maps insert identities

### Adjunction

The nerve and realization form an adjoint pair:
  |·| ⊣ N : sSet ⇆ Cat

Here |S| is the fundamental category of S, and not a space.

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `Chain'` | Composable chain of n morphisms |
| `nerve_isComp_iff` | A 2-simplex of the nerve is a commutative triangle |
| `nerveInnerKan` | The nerve of a category fills inner horns |
| `AbstractNerveData` | A simplicial set isomorphic to the nerve |
| `nerve_degen_id` | The degeneracy of an object is its identity morphism |
| `NerveAdjunctionData` | An adjunction between simplicial sets and small categories |
| `trivialAdjunction` | Components and constant simplicial sets; not the nerve |
| `RealizationData` | The universal set for the simplices: the components |
| `GroupoidData` | Groupoid (category with inverses) |
| `groupoidKan` | The nerve of a groupoid is a Kan complex |
| `groupoidMinimal` | It is minimal if isomorphic objects are equal |

The left adjoint `|·|` of the nerve functor, the fundamental category, is not constructed
here: `NerveAdjunctionData` says what an adjunction is, and the only example is
`trivialAdjunction`, whose right adjoint is not the nerve functor.  The topological
realization of a simplicial set is Mathlib's `SSet.toTop`.

## References

- Segal, "Categories and cohomology theories"
- Goerss & Jardine, "Simplicial Homotopy Theory"
- Mac Lane, "Categories for the Working Mathematician"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace NerveRealization

open KanComplex

universe u v

/-! ## Small Category Data -/

/-! `SmallCatData`, chains of morphisms (`SmallCatData.Chain`) and the simplicial set `nerve`
are defined in `ComputationalPaths.Path.Homotopy.SimplicialSet`. -/

namespace SmallCatData

variable (C : SmallCatData)

/-- `Path`-typed left identity. -/
noncomputable def id_comp_path {a b : C.Obj} (f : C.Hom a b) :
    Path (C.comp (C.id a) f) f :=
  Path.stepChain (C.id_comp f)

/-- `Path`-typed right identity. -/
noncomputable def comp_id_path {a b : C.Obj} (f : C.Hom a b) :
    Path (C.comp f (C.id b)) f :=
  Path.stepChain (C.comp_id f)

/-- `Path`-typed associativity. -/
noncomputable def comp_assoc_path {a b c d : C.Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) :
    Path (C.comp (C.comp f g) h) (C.comp f (C.comp g h)) :=
  Path.stepChain (C.comp_assoc f g h)

/-- The left unit path of a category cancels with its inverse. -/
noncomputable def id_comp_cancel_rweq {a b : C.Obj} (f : C.Hom a b) :
    RwEq
      (Path.trans (Path.symm (id_comp_path (C := C) f)) (id_comp_path (C := C) f))
      (Path.refl f) :=
  rweq_of_step
    (Step.symm_trans (A := C.Hom a b) (p := id_comp_path (C := C) f))

/-- The right unit path of a category cancels with its inverse. -/
noncomputable def comp_id_cancel_rweq {a b : C.Obj} (f : C.Hom a b) :
    RwEq
      (Path.trans (comp_id_path (C := C) f) (Path.symm (comp_id_path (C := C) f)))
      (Path.refl (C.comp f (C.id b))) :=
  rweq_of_step
    (Step.trans_symm (A := C.Hom a b) (p := comp_id_path (C := C) f))

/-- The associativity path of a category cancels with its inverse. -/
noncomputable def comp_assoc_cancel_rweq {a b c d : C.Obj}
    (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d) :
    RwEq
      (Path.trans
        (comp_assoc_path (C := C) f g h)
        (Path.symm (comp_assoc_path (C := C) f g h)))
      (Path.refl (C.comp (C.comp f g) h)) :=
  rweq_of_step
    (Step.trans_symm (A := C.Hom a d) (p := comp_assoc_path (C := C) f g h))

end SmallCatData

/-! ## Composable Chains -/

/-- A composable chain of n morphisms, using a dependent list-like structure. -/
structure Chain' (C : SmallCatData) (n : Nat) where
  /-- Objects indexed by Fin (n + 1). -/
  vertices : Fin (n + 1) → C.Obj
  /-- Morphism from vertex i to vertex i+1. -/
  edges : (i : Fin n) → C.Hom (vertices ⟨i.val, by omega⟩)
                                (vertices ⟨i.val + 1, by omega⟩)

namespace Chain'

variable {C : SmallCatData}

/-- The source of a chain (first vertex). -/
noncomputable def source {n : Nat} (ch : Chain' C n) : C.Obj :=
  ch.vertices ⟨0, by omega⟩

/-- The target of a chain (last vertex). -/
noncomputable def target {n : Nat} (ch : Chain' C n) : C.Obj :=
  ch.vertices ⟨n, by omega⟩

/-- A 0-chain from a single object. -/
noncomputable def ofObj (a : C.Obj) : Chain' C 0 where
  vertices := fun _ => a
  edges := fun i => Fin.elim0 i

/-- A 1-chain from a morphism. -/
noncomputable def ofMor {a b : C.Obj} (f : C.Hom a b) : Chain' C 1 where
  vertices := fun i => if i.val = 0 then a else b
  edges := fun ⟨i, hi⟩ => by
    have : i = 0 := by omega
    subst this
    simp
    exact f

end Chain'

/-! ## Triangles and inner horns in the nerve -/

/-- The edge of the nerve given by a morphism. -/
def nerveEdge {C : SmallCatData.{u}} {a b : C.Obj} (f : C.Hom a b) : (nerve C).obj 1 :=
  ⟨a, b, f, ⟨⟩⟩

/-- A 2-simplex of the nerve with edges `f`, `g` and `h` exists exactly when `h` is the
composite of `f` and `g`. -/
theorem nerve_isComp_iff {C : SmallCatData.{u}} {a b c : C.Obj} (f : C.Hom a b)
    (g : C.Hom b c) (h : C.Hom a c) :
    (∃ σ : (nerve C).obj 2, (nerve C).face 1 ⟨2, by omega⟩ σ = nerveEdge f ∧
      (nerve C).face 1 ⟨0, by omega⟩ σ = nerveEdge g ∧
      (nerve C).face 1 ⟨1, by omega⟩ σ = nerveEdge h) ↔ h = C.comp f g := by
  constructor
  · rintro ⟨⟨a', b', f', c', g', ⟨⟩⟩, h2, h0, h1⟩
    cases h2
    cases h0
    cases h1
    rfl
  · rintro rfl
    exact ⟨⟨a, b, f, c, g, ⟨⟩⟩, rfl, rfl, rfl⟩

/-- A simplex of positive dimension is determined by its first face and its first
morphism. -/
def firstEdge {C : SmallCatData.{u}} {n : Nat} (x : (nerve C).obj (n + 1)) :
    Σ a b, C.Hom a b :=
  ⟨x.1, x.2.1, x.2.2.1⟩

theorem nerve_ext_zero {C : SmallCatData.{u}} {n : Nat} {x y : (nerve C).obj (n + 1)}
    (h : (nerve C).face n (firstFace n) x = (nerve C).face n (firstFace n) y)
    (he : firstEdge x = firstEdge y) : x = y := by
  obtain ⟨a, b, f, r⟩ := x
  obtain ⟨a', b', f', r'⟩ := y
  cases he
  cases h
  rfl

/-- Leaving out a vertex other than the first two does not change the first morphism. -/
theorem firstEdge_face {C : SmallCatData.{u}} {n : Nat} (i : Fin (n + 3)) (hi : 2 ≤ i.val)
    (x : (nerve C).obj (n + 2)) : firstEdge ((nerve C).face (n + 1) i x) = firstEdge x := by
  obtain ⟨a, b, f, c, g, r⟩ := x
  match i, hi with
  | ⟨_ + 2, _⟩, _ => rfl

/-- An edge of the nerve is its morphism. -/
theorem nerve_ext_edge {C : SmallCatData.{u}} {x y : (nerve C).obj 1}
    (he : firstEdge x = firstEdge y) : x = y := by
  obtain ⟨a, b, f, ⟨⟩⟩ := x
  obtain ⟨a', b', f', ⟨⟩⟩ := y
  cases he
  rfl

/-- Put a morphism before a chain. -/
def nerveCons {C : SmallCatData.{u}} {n : Nat} (e : Σ a b, C.Hom a b) (x : (nerve C).obj n)
    (h : e.2.1 = x.1) : (nerve C).obj (n + 1) :=
  ⟨e.1, x.1, h ▸ e.2.2, x.2⟩

theorem nerveCons_first {C : SmallCatData.{u}} {n : Nat} (e : Σ a b, C.Hom a b)
    (x : (nerve C).obj n) (h : e.2.1 = x.1) :
    (nerve C).face n (firstFace n) (nerveCons e x h) = x := rfl

theorem firstEdge_cons {C : SmallCatData.{u}} {n : Nat} (e : Σ a b, C.Hom a b)
    (x : (nerve C).obj n) (h : e.2.1 = x.1) : firstEdge (nerveCons e x h) = e := by
  obtain ⟨a, b, f⟩ := e
  obtain ⟨b', r⟩ := x
  cases h
  rfl

/-- Simplices of the nerve glue along the first and the last face. -/
def nerveEndGluing (C : SmallCatData.{u}) : EndGluing (nerve C) where
  glue := fun n b c h => nerveCons (firstEdge c) b (_root_.congrArg Sigma.fst h)
  glue_first := fun _ _ _ _ => rfl
  glue_last := fun n b c h => by
    refine nerve_ext_zero ?_ ?_
    · refine ((nerve_identities C).face_face n (firstFace _) (lastFace _) (Nat.succ_pos _)
        _).trans ?_
      exact h.symm
    · exact (firstEdge_face _ (Nat.le_add_left 2 n) _).trans (firstEdge_cons _ _ _)
  ext := fun n x y h0 hl => by
    refine nerve_ext_zero h0 ?_
    rw [← firstEdge_face (lastFace _) (Nat.le_add_left 2 n) x, hl,
      firstEdge_face _ (Nat.le_add_left 2 n)]

/-- The nerve of a small category fills inner horns. -/
def nerveInnerKan (C : SmallCatData.{u}) : InnerKanProperty (nerve C) :=
  (nerveEndGluing C).innerKan (nerve_identities C)

/-! ## Abstract Nerve Data -/

/-- A nerve of `C`: a simplicial set with an isomorphism to `nerve C`. -/
structure AbstractNerveData.{u_1, u_2} (C : SmallCatData.{u_1}) where
  /-- The underlying simplicial set. -/
  sset : SSetData.{u_2}
  /-- The isomorphism to the simplicial set of composable chains. -/
  iso : SSetIso sset (nerve C)

namespace AbstractNerveData

/-- The simplicial set of composable chains is a nerve. -/
def canonical (C : SmallCatData.{u}) : AbstractNerveData C where
  sset := nerve C
  iso :=
    { toMap := SSetMap.id _
      inv := fun _ x => x
      left_inv := fun _ _ => rfl
      right_inv := fun _ _ => rfl }

variable {C : SmallCatData.{u}} (N : AbstractNerveData.{u, v} C)

/-- 0-simplices are objects. -/
def obj_equiv : SimpleEquiv (N.sset.obj 0) C.Obj where
  toFun := fun x => (N.iso.toMap.map 0 x).1
  invFun := fun a => N.iso.inv 0 ⟨a, ⟨⟩⟩
  left_inv := fun x => N.iso.left_inv 0 x
  right_inv := fun a => _root_.congrArg Sigma.fst (N.iso.right_inv 0 ⟨a, ⟨⟩⟩)

/-- The morphism of a 1-simplex. -/
def one_simplex_data (e : N.sset.obj 1) : Σ (a b : C.Obj), C.Hom a b :=
  firstEdge (N.iso.toMap.map 1 e)

/-- 1-simplices correspond to morphisms. -/
theorem one_simplex_data_bijective : Function.Bijective N.one_simplex_data := by
  constructor
  · intro x y h
    exact N.iso.injective 1 (nerve_ext_edge h)
  · rintro ⟨a, b, f⟩
    refine ⟨N.iso.inv 1 (nerveEdge f), ?_⟩
    show firstEdge (N.iso.toMap.map 1 (N.iso.inv 1 (nerveEdge f))) = _
    rw [N.iso.right_inv]
    rfl

/-- A nerve satisfies the simplicial identities. -/
theorem identities : SimplicialIdentities N.sset := N.iso.identities (nerve_identities C)

/-- A nerve fills inner horns. -/
def innerKan : InnerKanProperty N.sset := N.iso.innerKan (nerveInnerKan C)

end AbstractNerveData

/-- The degenerate 1-simplex at an object is the identity morphism of the object. -/
theorem nerve_degen_id (C : SmallCatData) (N : AbstractNerveData C)
    (a : N.sset.obj 0) :
    N.one_simplex_data (N.sset.degen 0 ⟨0, by omega⟩ a) =
      ⟨N.obj_equiv.toFun a, N.obj_equiv.toFun a, C.id _⟩ := by
  show firstEdge (N.iso.toMap.map 1 (N.sset.degen 0 _ a)) = _
  rw [N.iso.toMap.map_degen]
  rfl

/-! ## Realization in sets

If every topological simplex is replaced by a point, the realization of a simplicial set is
its set of components. -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- The universal set that receives all simplices compatibly with faces and degeneracies.
It is the set of components of `sset`.  The topological realization glues standard simplices in the
same way; here each of them is replaced by a point. -/
structure RealizationData.{u_1} where
  /-- Input: a simplicial set. -/
  sset : SSetData.{u_1}
  /-- Output: a type (the set of components). -/
  realization : Type u
  /-- Each n-simplex maps to the realization. -/
  embed : ∀ n, sset.obj n → realization
  /-- A simplex and its faces have the same image. -/
  embed_face : ∀ n i x, embed n (sset.face n i x) = embed (n + 1) x
  /-- A simplex and its degeneracies have the same image. -/
  embed_degen : ∀ n i x, embed (n + 1) (sset.degen n i x) = embed n x
  /-- Every family of maps that is compatible with faces and degeneracies factors through the
  realization. -/
  desc : ∀ {Y : Type u} (g : ∀ n, sset.obj n → Y),
    (∀ n i x, g n (sset.face n i x) = g (n + 1) x) →
    (∀ n i x, g (n + 1) (sset.degen n i x) = g n x) → realization → Y
  desc_embed : ∀ {Y : Type u} (g : ∀ n, sset.obj n → Y) h h' n x,
    desc g h h' (embed n x) = g n x
  /-- The factorization is unique. -/
  desc_unique : ∀ {Y : Type u} (k l : realization → Y),
    (∀ n x, k (embed n x) = l (embed n x)) → k = l

/-- A simplex is joined to its faces and its degeneracies. -/
inductive SameComponent (S : SSetData.{u}) : (Σ n, S.obj n) → (Σ n, S.obj n) → Prop
  | face (n : Nat) (i : Fin (n + 2)) (x : S.obj (n + 1)) :
      SameComponent S ⟨n, S.face n i x⟩ ⟨n + 1, x⟩
  | degen (n : Nat) (i : Fin (n + 1)) (x : S.obj n) :
      SameComponent S ⟨n + 1, S.degen n i x⟩ ⟨n, x⟩

/-- The set of components of a simplicial set. -/
def Component (S : SSetData.{u}) : Type u := Quot (SameComponent S)

/-- The component of a simplex. -/
def Component.of {S : SSetData.{u}} (n : Nat) (x : S.obj n) : Component S := Quot.mk _ ⟨n, x⟩

/-- The components are the realization in sets. -/
def componentRealization (S : SSetData.{u}) : RealizationData.{u, u} where
  sset := S
  realization := Component S
  embed := Component.of
  embed_face := fun n i x => Quot.sound (.face n i x)
  embed_degen := fun n i x => Quot.sound (.degen n i x)
  desc := fun g h h' => Quot.lift (fun x => g x.1 x.2) (fun _ _ r => by
    cases r with
    | face n i x => exact h n i x
    | degen n i x => exact h' n i x)
  desc_embed := fun _ _ _ _ _ => rfl
  desc_unique := fun k l h => funext fun x => by
    induction x using Quot.ind with
    | _ x => exact h x.1 x.2

/-- A point is not the realization of the simplicial set with two points. -/
theorem realization_ne_point (R : RealizationData.{0, 0})
    (h : R.sset = discreteSSet Bool) : ∃ x y : R.realization, x ≠ y := by
  revert h
  obtain ⟨S, X, e, hf, hd, desc, desc_e, -⟩ := R
  intro h
  subst h
  refine ⟨e 0 true, e 0 false, fun h => ?_⟩
  have h' := _root_.congrArg (desc (Y := Bool) (fun _ x => x) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)) h
  have h'' : true = false := (desc_e (Y := Bool) (fun _ x => x) _ _ 0 true).symm.trans
    (h'.trans (desc_e (Y := Bool) (fun _ x => x) _ _ 0 false))
  exact Bool.noConfusion h''

/-! ## Adjunction Data -/

/-- A functor between small categories. -/
@[ext]
structure SmallFunctor (C : SmallCatData.{u}) (D : SmallCatData.{v}) where
  /-- Action on objects. -/
  obj : C.Obj → D.Obj
  /-- Action on morphisms. -/
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.comp f g) = D.comp (map f) (map g)

namespace SmallFunctor

/-- The identity functor. -/
def id (C : SmallCatData.{u}) : SmallFunctor C C where
  obj := fun a => a
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The composite of two functors, first `F` and then `G`. -/
def comp {C D E : SmallCatData.{u}} (F : SmallFunctor C D) (G : SmallFunctor D E) :
    SmallFunctor C E where
  obj := fun a => G.obj (F.obj a)
  map := fun f => G.map (F.map f)
  map_id := fun a => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- The map of chains. -/
def mapChain {C D : SmallCatData.{u}} (F : SmallFunctor C D) :
    (n : Nat) → (a : C.Obj) → C.Chain n a → D.Chain n (F.obj a)
  | 0, _, _ => ⟨⟩
  | n + 1, _, ⟨b, f, r⟩ => ⟨F.obj b, F.map f, mapChain F n b r⟩

theorem mapChain_drop {C D : SmallCatData.{u}} (F : SmallFunctor C D) :
    (n i : Nat) → (a : C.Obj) → (r : C.Chain (n + 1) a) →
    F.mapChain n a (C.dropVertexSucc n i a r) =
      D.dropVertexSucc n i (F.obj a) (F.mapChain (n + 1) a r)
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, ⟨_, f, c, g, r⟩ => by
      show (⟨F.obj c, F.map (C.comp f g), F.mapChain _ c r⟩ : Σ b, D.Hom _ b × D.Chain _ b) =
        ⟨F.obj c, D.comp (F.map f) (F.map g), F.mapChain _ c r⟩
      rw [F.map_comp]
  | n + 1, i + 1, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨F.obj b, F.map f, s⟩ : D.Chain (n + 1) _))
        (mapChain_drop F n i b r)

theorem mapChain_insert {C D : SmallCatData.{u}} (F : SmallFunctor C D) :
    (i n : Nat) → (a : C.Obj) → (r : C.Chain n a) →
    F.mapChain (n + 1) a (C.insertId i n a r) = D.insertId i n (F.obj a) (F.mapChain n a r)
  | 0, n, a, r => by
      show (⟨F.obj a, F.map (C.id a), F.mapChain n a r⟩ : Σ b, D.Hom _ b × D.Chain _ b) =
        ⟨F.obj a, D.id _, F.mapChain n a r⟩
      rw [F.map_id]
  | _ + 1, 0, a, r => by
      show (⟨F.obj a, F.map (C.id a), F.mapChain 0 a r⟩ : Σ b, D.Hom _ b × D.Chain _ b) =
        ⟨F.obj a, D.id _, F.mapChain 0 a r⟩
      rw [F.map_id]
  | i + 1, n + 1, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨F.obj b, F.map f, s⟩ : D.Chain (n + 2) _))
        (mapChain_insert F i n b r)

/-- The map of nerves given by a functor. -/
def nerveMap {C D : SmallCatData.{u}} (F : SmallFunctor C D) : SSetMap (nerve C) (nerve D) where
  map := fun n x => ⟨F.obj x.1, F.mapChain n x.1 x.2⟩
  map_face := fun n ⟨i, hi⟩ x => by
    match i, x with
    | 0, ⟨_, _, _, _⟩ => rfl
    | i + 1, ⟨a, r⟩ => exact _root_.congrArg (Sigma.mk (F.obj a)) (F.mapChain_drop n i a r)
  map_degen := fun n ⟨i, hi⟩ ⟨a, r⟩ =>
    _root_.congrArg (Sigma.mk (F.obj a)) (F.mapChain_insert i n a r)

theorem mapChain_id (C : SmallCatData.{u}) : (n : Nat) → (a : C.Obj) → (r : C.Chain n a) →
    (SmallFunctor.id C).mapChain n a r = r
  | 0, _, _ => rfl
  | n + 1, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 1) _)) (mapChain_id C n b r)

theorem mapChain_comp {C D E : SmallCatData.{u}} (F : SmallFunctor C D) (G : SmallFunctor D E) :
    (n : Nat) → (a : C.Obj) → (r : C.Chain n a) →
      (F.comp G).mapChain n a r = G.mapChain n (F.obj a) (F.mapChain n a r)
  | 0, _, _ => rfl
  | n + 1, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨G.obj (F.obj b), G.map (F.map f), s⟩ : E.Chain (n + 1) _))
        (mapChain_comp F G n b r)

/-- The nerve respects identities. -/
theorem nerveMap_id (C : SmallCatData.{u}) (n : Nat) (x : (nerve C).obj n) :
    (nerveMap (SmallFunctor.id C)).map n x = x :=
  _root_.congrArg (Sigma.mk x.1) (mapChain_id C n x.1 x.2)

/-- The nerve respects composites. -/
theorem nerveMap_comp {C D E : SmallCatData.{u}} (F : SmallFunctor C D) (G : SmallFunctor D E)
    (n : Nat) (x : (nerve C).obj n) :
    (nerveMap (F.comp G)).map n x = (nerveMap G).map n ((nerveMap F).map n x) :=
  _root_.congrArg (Sigma.mk (G.obj (F.obj x.1))) (mapChain_comp F G n x.1 x.2)

end SmallFunctor

/-- An adjunction between simplicial sets and small categories, with the right adjoint in the
place of the nerve functor and the left adjoint in the place of the realization.  For the
nerve itself, `nerve` is `NerveRealization.nerve` and `nerveMap` is `SmallFunctor.nerveMap`. -/
structure NerveAdjunctionData where
  /-- The right adjoint on categories. -/
  nerve : SmallCatData.{u} → SSetData.{u}
  /-- The right adjoint on functors. -/
  nerveMap : ∀ {C D : SmallCatData.{u}}, SmallFunctor C D → SSetMap (nerve C) (nerve D)
  /-- The left adjoint on simplicial sets. -/
  realize : SSetData.{u} → SmallCatData.{u}
  /-- The left adjoint on simplicial maps. -/
  realizeMap : ∀ {S T : SSetData.{u}}, SSetMap S T → SmallFunctor (realize S) (realize T)
  /-- The right adjoint is a functor. -/
  nerveMap_id : ∀ (C : SmallCatData.{u}) (n : Nat) (x : (nerve C).obj n),
    (nerveMap (SmallFunctor.id C)).map n x = x
  nerveMap_comp : ∀ {C D E : SmallCatData.{u}} (F : SmallFunctor C D) (G : SmallFunctor D E)
    (n : Nat) (x : (nerve C).obj n),
    (nerveMap (F.comp G)).map n x = (nerveMap G).map n ((nerveMap F).map n x)
  /-- The left adjoint is a functor. -/
  realizeMap_id : ∀ S : SSetData.{u}, realizeMap (SSetMap.id S) = SmallFunctor.id (realize S)
  realizeMap_comp : ∀ {S T U : SSetData.{u}} (F : SSetMap S T) (G : SSetMap T U),
    realizeMap (F.comp G) = (realizeMap F).comp (realizeMap G)
  /-- Unit: a simplicial map `S → N(|S|)`. -/
  unitMap : ∀ S : SSetData.{u}, SSetMap S (nerve (realize S))
  /-- Counit: a functor `|N(C)| → C`. -/
  counitMap : ∀ C : SmallCatData.{u}, SmallFunctor (realize (nerve C)) C
  /-- The unit is natural. -/
  unit_natural : ∀ {S T : SSetData.{u}} (F : SSetMap S T) (n : Nat) (x : S.obj n),
    (unitMap T).map n (F.map n x) = (nerveMap (realizeMap F)).map n ((unitMap S).map n x)
  /-- The counit is natural. -/
  counit_natural : ∀ {C D : SmallCatData.{u}} (F : SmallFunctor C D),
    (counitMap C).comp F = (realizeMap (nerveMap F)).comp (counitMap D)
  /-- Triangle identity for the left adjoint. -/
  triangle_realize : ∀ S : SSetData.{u},
    (realizeMap (unitMap S)).comp (counitMap (realize S)) = SmallFunctor.id _
  /-- Triangle identity for the right adjoint. -/
  triangle_nerve : ∀ (C : SmallCatData.{u}) (n : Nat) (x : (nerve C).obj n),
    (nerveMap (counitMap C)).map n ((unitMap (nerve C)).map n x) = x

namespace NerveAdjunctionData

variable (adj : NerveAdjunctionData.{u})

/-- `Path`-typed unit naturality. -/
noncomputable def unit_natural_path {S T : SSetData.{u}} (F : SSetMap S T) (n : Nat)
    (x : S.obj n) :
    Path ((adj.unitMap T).map n (F.map n x))
      ((adj.nerveMap (adj.realizeMap F)).map n ((adj.unitMap S).map n x)) :=
  Path.stepChain (adj.unit_natural F n x)

end NerveAdjunctionData

/-- The category with only identity morphisms. -/
def discreteCat (X : Type u) : SmallCatData.{u} where
  Obj := X
  Hom := fun a b => ULift (PLift (a = b))
  id := fun _ => ⟨⟨rfl⟩⟩
  comp := fun f g => ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The functor out of a discrete category given by a map on objects. -/
def discreteFunctor {X : Type u} {C : SmallCatData.{u}} (f : X → C.Obj) :
    SmallFunctor (discreteCat X) C where
  obj := f
  map := fun {a _} e => e.down.down ▸ C.id (f a)
  map_id := fun _ => rfl
  map_comp := fun {_ _ _} e e' => by
    obtain ⟨⟨h⟩⟩ := e
    obtain ⟨⟨h'⟩⟩ := e'
    cases h
    cases h'
    exact (C.id_comp _).symm

/-- A functor out of a discrete category is determined by its action on objects. -/
theorem discreteFunctor_ext {X : Type u} {C : SmallCatData.{u}}
    {F G : SmallFunctor (discreteCat X) C} (h : ∀ x, F.obj x = G.obj x) : F = G := by
  revert h
  obtain ⟨f, m, hm, -⟩ := F
  obtain ⟨g, m', hm', -⟩ := G
  intro h
  obtain rfl : f = g := funext h
  have hmm : @m = @m' := by
    funext a b ⟨⟨e⟩⟩
    cases e
    exact (hm a).trans (hm' a).symm
  cases hmm
  rfl

/-- The adjunction between components and constant simplicial sets: `S` goes to the discrete
category on its components, and `C` to the constant simplicial set on its objects.  Its right
adjoint forgets the morphisms (`trivialAdjunction_forgets_morphisms`), so it isn't the nerve
functor. -/
def trivialAdjunction : NerveAdjunctionData.{u} where
  nerve := fun C => discreteSSet C.Obj
  nerveMap := fun F =>
    { map := fun _ x => F.obj x
      map_face := fun _ _ _ => rfl
      map_degen := fun _ _ _ => rfl }
  realize := fun S => discreteCat (Component S)
  realizeMap := fun {S T} F => discreteFunctor (C := discreteCat (Component T))
    (Quot.lift (fun x => Component.of x.1 (F.map x.1 x.2)) (fun _ _ r => by
      cases r with
      | face n i x =>
        show Component.of n (F.map n (S.face n i x)) = Component.of (n + 1) (F.map (n + 1) x)
        rw [F.map_face]
        exact Quot.sound (.face n i _)
      | degen n i x =>
        show Component.of (n + 1) (F.map (n + 1) (S.degen n i x)) = Component.of n (F.map n x)
        rw [F.map_degen]
        exact Quot.sound (.degen n i _)))
  nerveMap_id := fun _ _ _ => rfl
  nerveMap_comp := fun _ _ _ _ => rfl
  realizeMap_id := fun S => discreteFunctor_ext fun x => by
    induction x using Quot.ind with | _ x => rfl
  realizeMap_comp := fun F G => discreteFunctor_ext fun x => by
    induction x using Quot.ind with | _ x => rfl
  unitMap := fun S =>
    { map := Component.of
      map_face := fun n i x => Quot.sound (.face n i x)
      map_degen := fun n i x => Quot.sound (.degen n i x) }
  counitMap := fun C => discreteFunctor (Quot.lift (fun x => x.2) (fun _ _ r => by
    cases r <;> rfl))
  unit_natural := fun _ _ _ => rfl
  counit_natural := fun F => discreteFunctor_ext fun x => by
    induction x using Quot.ind with | _ x => rfl
  triangle_realize := fun S => discreteFunctor_ext fun x => by
    induction x using Quot.ind with | _ x => rfl
  triangle_nerve := fun _ _ _ => rfl

/-! ## Groupoid Data -/

/-- A groupoid is a category where every morphism is invertible. -/
structure GroupoidData.{u_1} extends SmallCatData.{u_1} where
  /-- Every morphism has an inverse. -/
  inv : ∀ {a b}, toSmallCatData.Hom a b → toSmallCatData.Hom b a
  /-- Left inverse law. -/
  inv_comp : ∀ {a b} (f : toSmallCatData.Hom a b),
    toSmallCatData.comp (inv f) f = toSmallCatData.id b
  /-- Right inverse law. -/
  comp_inv : ∀ {a b} (f : toSmallCatData.Hom a b),
    toSmallCatData.comp f (inv f) = toSmallCatData.id a

namespace GroupoidData

variable (G : GroupoidData)

/-- `Path`-typed left inverse. -/
noncomputable def inv_comp_path {a b : G.Obj} (f : G.Hom a b) :
    Path (G.comp (G.inv f) f) (G.id b) :=
  Path.stepChain (G.inv_comp f)

/-- `Path`-typed right inverse. -/
noncomputable def comp_inv_path {a b : G.Obj} (f : G.Hom a b) :
    Path (G.comp f (G.inv f)) (G.id a) :=
  Path.stepChain (G.comp_inv f)

/-- The left inverse path of a groupoid cancels with its inverse. -/
noncomputable def inv_comp_cancel_rweq {a b : G.Obj} (f : G.Hom a b) :
    RwEq
      (Path.trans (Path.symm (inv_comp_path (G := G) f)) (inv_comp_path (G := G) f))
      (Path.refl (G.id b)) :=
  rweq_of_step
    (Step.symm_trans (A := G.Hom b b) (p := inv_comp_path (G := G) f))

/-- The right inverse path of a groupoid cancels with its inverse. -/
noncomputable def comp_inv_cancel_rweq {a b : G.Obj} (f : G.Hom a b) :
    RwEq
      (Path.trans (comp_inv_path (G := G) f) (Path.symm (comp_inv_path (G := G) f)))
      (Path.refl (G.comp f (G.inv f))) :=
  rweq_of_step
    (Step.trans_symm (A := G.Hom a a) (p := comp_inv_path (G := G) f))

/-- Inverse of identity is identity. -/
theorem inv_id (a : G.Obj) : G.inv (G.id a) = G.id a := by
  have h := G.inv_comp (G.id a)
  -- h : G.comp (G.inv (G.id a)) (G.id a) = G.id a
  -- We need: G.inv (G.id a) = G.id a
  -- From comp_id: G.comp (G.inv (G.id a)) (G.id a) = G.inv (G.id a) ... no
  -- Actually comp_id says comp f (id b) = f
  -- Here: comp (inv (id a)) (id a) with inv (id a) : Hom a a
  -- So comp_id gives comp (inv (id a)) (id a) = inv (id a) when the id is at the right place
  -- We need the second argument to be id a, and the types match: Hom a a → Hom a a → Hom a a
  have h2 := G.comp_id (G.inv (G.id a))
  -- h2 : G.comp (G.inv (G.id a)) (G.id a) = G.inv (G.id a)
  rw [h2] at h
  exact h

/-- `Path`-typed inverse of identity. -/
noncomputable def inv_id_path (a : G.Obj) : Path (G.inv (G.id a)) (G.id a) :=
  Path.stepChain (G.inv_id a)

/-- Inverse of inverse is the original. -/
theorem inv_inv {a b : G.Obj} (f : G.Hom a b) : G.inv (G.inv f) = f := by
  -- inv f : Hom b a, inv (inv f) : Hom a b
  -- Strategy: comp (inv (inv f)) (inv f) = id a  [by inv_comp]
  --           comp (inv (inv f)) (inv f) = comp (inv (inv f)) (inv f)
  -- Also: comp_inv f : comp f (inv f) = id a
  -- And:  comp (comp (inv (inv f)) (inv f)) f = comp (inv (inv f)) (comp (inv f) f)  [assoc]
  -- inv_comp f : comp (inv f) f = id b
  -- So RHS = comp (inv (inv f)) (id b) = inv (inv f)  [comp_id]
  -- LHS: comp (comp (inv (inv f)) (inv f)) f
  -- inv_comp (inv f) : comp (inv (inv f)) (inv f) = id a
  -- So LHS = comp (id a) f = f  [id_comp]
  -- Thus inv (inv f) = f
  have step1 := G.comp_assoc (G.inv (G.inv f)) (G.inv f) f
  -- step1: comp (comp (inv (inv f)) (inv f)) f = comp (inv (inv f)) (comp (inv f) f)
  have step2 := G.inv_comp (G.inv f)
  -- step2: comp (inv (inv f)) (inv f) = id a
  have step3 := G.inv_comp f
  -- step3: comp (inv f) f = id b
  rw [step2] at step1
  rw [step3] at step1
  rw [G.id_comp] at step1
  rw [G.comp_id] at step1
  exact step1.symm

end GroupoidData

/-! ## Nerve of a Groupoid is a Kan Complex

The inner horns are filled as in every category.  For the two outer horns one morphism has to
be divided by another.
-/

section GroupoidNerve

variable {G : GroupoidData.{u}}

theorem GroupoidData.comp_inv_cancel {a b c : G.Obj} (f : G.Hom a b) (h : G.Hom a c) :
    G.comp f (G.comp (G.inv f) h) = h := by
  rw [← G.comp_assoc, G.comp_inv, G.id_comp]

theorem GroupoidData.inv_comp_cancel {a b c : G.Obj} (f : G.Hom a b) (h : G.Hom b c) :
    G.comp (G.inv f) (G.comp f h) = h := by
  rw [← G.comp_assoc, G.inv_comp, G.id_comp]

theorem GroupoidData.comp_cancel_inv {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) :
    G.comp (G.comp f g) (G.inv g) = f := by
  rw [G.comp_assoc, G.comp_inv, G.comp_id]

theorem GroupoidData.comp_inv_cancel_right {a b c : G.Obj} (h : G.Hom a c) (g : G.Hom b c) :
    G.comp (G.comp h (G.inv g)) g = h := by
  rw [G.comp_assoc, G.inv_comp, G.comp_id]

/-- The face index 1. -/
def secondFace (n : Nat) : Fin (n + 2) := ⟨1, by omega⟩

/-- The face index 2. -/
def thirdFace (n : Nat) : Fin (n + 3) := ⟨2, by omega⟩

/-- In the nerve of a groupoid a simplex is determined by its face `d₁` and its first
morphism. -/
theorem groupoid_ext_one {n : Nat} {x y : (nerve G.toSmallCatData).obj (n + 2)}
    (h : (nerve _).face (n + 1) (secondFace _) x = (nerve _).face (n + 1) (secondFace _) y)
    (he : firstEdge x = firstEdge y) : x = y := by
  obtain ⟨a, b, f, c, g, r⟩ := x
  obtain ⟨a', b', f', c', g', r'⟩ := y
  cases he
  have h1 : (⟨a, c, G.comp f g, r⟩ : Σ a, G.toSmallCatData.Chain (n + 1) a) =
    ⟨a, c', G.comp f g', r'⟩ := h
  have h1 : (⟨c, G.comp f g, r⟩ : Σ c, G.Hom a c × G.toSmallCatData.Chain n c) =
    ⟨c', G.comp f g', r'⟩ := eq_of_heq (Sigma.mk.inj h1).2
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
  obtain ⟨h3, rfl⟩ := Prod.mk.inj (eq_of_heq h2)
  have h4 : g = g' := by
    rw [← G.inv_comp_cancel f g, h3, G.inv_comp_cancel]
  rw [h4]

/-- In the nerve of a groupoid a simplex of dimension at least 2 is determined by its faces
`d₀` and `d₁`. -/
theorem groupoid_ext_zero_one {n : Nat} {x y : (nerve G.toSmallCatData).obj (n + 2)}
    (h0 : (nerve _).face (n + 1) (firstFace _) x = (nerve _).face (n + 1) (firstFace _) y)
    (h1 : (nerve _).face (n + 1) (secondFace _) x = (nerve _).face (n + 1) (secondFace _) y) :
    x = y := by
  obtain ⟨a, b, f, c, g, r⟩ := x
  obtain ⟨a', b', f', c', g', r'⟩ := y
  cases h0
  have h1 : (⟨a, c, G.comp f g, r⟩ : Σ a, G.toSmallCatData.Chain (n + 1) a) =
    ⟨a', c, G.comp f' g, r⟩ := h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
  have h2 : (⟨c, G.comp f g, r⟩ : Σ c, G.Hom a c × G.toSmallCatData.Chain n c) =
    ⟨c, G.comp f' g, r⟩ := eq_of_heq h2
  have h2 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).1
  have h4 : f = f' := by
    rw [← G.comp_cancel_inv f g, h2, G.comp_cancel_inv]
  rw [h4]

/-- The simplex with face `d₁` equal to `z` and first morphism `e`. -/
def groupoidInsert {n : Nat} (z : (nerve G.toSmallCatData).obj (n + 1))
    (e : Σ a b, G.Hom a b) (h : z.1 = e.1) : (nerve G.toSmallCatData).obj (n + 2) :=
  ⟨e.1, e.2.1, e.2.2, z.2.1, G.comp (G.inv e.2.2) (h ▸ z.2.2.1), z.2.2.2⟩

theorem groupoidInsert_face {n : Nat} (z : (nerve G.toSmallCatData).obj (n + 1))
    (e : Σ a b, G.Hom a b) (h : z.1 = e.1) :
    (nerve _).face (n + 1) (secondFace _) (groupoidInsert z e h) = z := by
  obtain ⟨a, c, k, r⟩ := z
  obtain ⟨a', b, f⟩ := e
  cases h
  show (⟨a, c, G.comp f (G.comp (G.inv f) k), r⟩ : Σ a, G.toSmallCatData.Chain (n + 1) a) = _
  rw [G.comp_inv_cancel]

theorem firstEdge_insert {n : Nat} (z : (nerve G.toSmallCatData).obj (n + 1))
    (e : Σ a b, G.Hom a b) (h : z.1 = e.1) : firstEdge (groupoidInsert z e h) = e := rfl

/-- The filler of a horn that lacks the face `d₀`. -/
def fillFirst {m : Nat} (horn : HornData (nerve G.toSmallCatData) (m + 1) (firstFace _)) :
    HornFiller _ (m + 1) (firstFace _) horn :=
  have n1 : secondFace (m + 1) ≠ firstFace (m + 1) := fun e =>
    absurd (_root_.congrArg Fin.val e) Nat.one_ne_zero
  have n2 : thirdFace m ≠ firstFace (m + 1) := fun e =>
    absurd (_root_.congrArg Fin.val e) (Nat.succ_ne_zero 1)
  have h21 := horn.compat (secondFace _) (thirdFace _) n1 n2 (Nat.lt_succ_self 1)
  { simplex := groupoidInsert (horn.faces _ n1) (firstEdge (horn.faces _ n2))
      (_root_.congrArg Sigma.fst h21).symm
    face_match := fun i hi => by
      have i0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
      by_cases i1 : i = secondFace (m + 1)
      · subst i1; exact groupoidInsert_face _ _ _
      have i2 : 2 ≤ i.val := by
        have : i.val ≠ 1 := fun e => i1 (Fin.ext e)
        omega
      have he : firstEdge (horn.faces i hi) = firstEdge (horn.faces _ n2) := by
        by_cases i3 : i.val = 2
        · have : i = thirdFace _ := Fin.ext i3
          subst this; rfl
        · cases m with
          | zero => have := i.2; exact absurd (show i.val = 2 by omega) i3
          | succ p =>
            have h := horn.compat (thirdFace _) i n2 hi (show 2 < i.val by omega)
            have h' := _root_.congrArg firstEdge h
            exact (firstEdge_face _ (Nat.le_refl 2) _).symm.trans (h'.trans
              (firstEdge_face _ (show 2 ≤ i.val - 1 by omega) _))
      cases m with
      | zero =>
          exact nerve_ext_edge ((firstEdge_face i i2 _).trans he.symm)
      | succ p =>
          refine groupoid_ext_one ?_ ?_
          · refine ((nerve_identities _).face_face (p + 1) (secondFace _) i i2 _).trans ?_
            refine (_root_.congrArg _ (groupoidInsert_face _ _ _)).trans ?_
            exact (horn.compat (secondFace _) i n1 hi i2).symm
          · exact (firstEdge_face i i2 _).trans he.symm }

/-- The filler of a horn `Λ²₂`, which lacks the first morphism. -/
def fillLastTwo (horn : HornData (nerve G.toSmallCatData) 1 (lastFace _)) :
    HornFiller _ 1 (lastFace _) horn :=
  have n0 : firstFace 1 ≠ lastFace 1 := by decide
  have n1 : secondFace 1 ≠ lastFace 1 := by decide
  have h : (horn.faces _ n0).2.1 = (horn.faces _ n1).2.1 := (_root_.congrArg Sigma.fst
    (horn.compat (firstFace _) (secondFace _) n0 n1 (Nat.succ_pos 0))).symm
  { simplex := ⟨(horn.faces _ n1).1, (horn.faces _ n0).1,
      G.comp (horn.faces _ n1).2.2.1 (G.inv (h ▸ (horn.faces _ n0).2.2.1)),
      (horn.faces _ n0).2.1, (horn.faces _ n0).2.2.1, ⟨⟩⟩
    face_match := fun i hi => by
      have i2 : i.val ≠ 2 := fun e => hi (Fin.ext e)
      have hi' := i.2
      by_cases i0 : i = firstFace 1
      · subst i0; rfl
      have i1 : i = secondFace 1 := by
        have : i.val ≠ 0 := fun e => i0 (Fin.ext e)
        exact Fin.ext (show i.val = 1 by omega)
      subst i1
      revert h
      generalize horn.faces _ n0 = y
      generalize horn.faces _ n1 = z
      obtain ⟨b, c, g, ⟨⟩⟩ := y
      obtain ⟨a, c', k, ⟨⟩⟩ := z
      intro h
      cases h
      show (⟨a, c, G.comp (G.comp k (G.inv g)) g, ⟨⟩⟩ : Σ a, G.toSmallCatData.Chain 1 a) = _
      rw [G.comp_inv_cancel_right] }

/-- The filler of a horn of dimension at least 3 that lacks the last face. -/
def fillLast {p : Nat} (horn : HornData (nerve G.toSmallCatData) (p + 2) (lastFace _)) :
    HornFiller _ (p + 2) (lastFace _) horn :=
  have n0 : firstFace (p + 2) ≠ lastFace (p + 2) := fun e =>
    absurd (_root_.congrArg Fin.val e) (Nat.succ_ne_zero (p + 2)).symm
  have n1 : secondFace (p + 2) ≠ lastFace (p + 2) := fun e =>
    absurd (_root_.congrArg Fin.val e) (show (1 : Nat) ≠ p + 3 by omega)
  have n2 : thirdFace (p + 1) ≠ lastFace (p + 2) := fun e =>
    absurd (_root_.congrArg Fin.val e) (show (2 : Nat) ≠ p + 3 by omega)
  have h20 := horn.compat (firstFace _) (thirdFace _) n0 n2 (Nat.succ_pos 1)
  let x := nerveCons (firstEdge (horn.faces _ n2)) (horn.faces _ n0)
    (_root_.congrArg Sigma.fst h20)
  have x0 : (nerve _).face (p + 2) (firstFace _) x = horn.faces _ n0 := rfl
  have xe : firstEdge x = firstEdge (horn.faces _ n2) := firstEdge_cons _ _ _
  have low : ∀ i hi, 2 ≤ i.val → (nerve _).face (p + 2) i x = horn.faces i hi := by
    intro i hi i2
    refine nerve_ext_zero ?_ ?_
    · refine ((nerve_identities _).face_face (p + 1) (firstFace _) i
        (show 0 < i.val by omega) x).trans ?_
      rw [x0]
      exact (horn.compat (firstFace _) i n0 hi (show 0 < i.val by omega)).symm
    · refine (firstEdge_face i i2 _).trans (xe.trans (Eq.symm ?_))
      by_cases i3 : i.val = 2
      · have : i = thirdFace _ := Fin.ext i3
        subst this; rfl
      · have h := horn.compat (thirdFace _) i n2 hi (show 2 < i.val by omega)
        have h' := _root_.congrArg firstEdge h
        exact (firstEdge_face _ (Nat.le_refl 2) _).symm.trans (h'.trans
          (firstEdge_face _ (show 2 ≤ i.val - 1 by omega) _))
  { simplex := x
    face_match := fun i hi => by
      by_cases i0 : i = firstFace (p + 2)
      · subst i0; exact x0
      by_cases i1 : i = secondFace (p + 2)
      · subst i1
        refine groupoid_ext_zero_one ?_ ?_
        · refine ((nerve_identities _).face_face (p + 1) (firstFace _) (secondFace _)
            (Nat.succ_pos 0) x).trans ?_
          rw [x0]
          exact (horn.compat (firstFace _) (secondFace _) n0 n1 (Nat.succ_pos 0)).symm
        · refine ((nerve_identities _).face_face (p + 1) (secondFace _) (thirdFace _)
            (Nat.lt_succ_self 1) x).symm.trans ?_
          rw [low _ n2 (Nat.le_refl 2)]
          exact horn.compat (secondFace _) (thirdFace _) n1 n2 (Nat.lt_succ_self 1)
      · refine low i hi ?_
        have h0 : i.val ≠ 0 := fun e => i0 (Fin.ext e)
        have h1 : i.val ≠ 1 := fun e => i1 (Fin.ext e)
        omega }

/-- A horn in dimension 1 is a vertex. -/
def fillPoint {S : SSetData.{u}} (hS : SimplicialIdentities S) (k : Fin 2)
    (horn : HornData S 0 k) : HornFiller S 0 k horn where
  simplex := S.degen 0 ⟨0, by omega⟩ (horn.faces (otherFace k) (otherFace_ne k))
  face_match := fun i hi => by
    have e : i = otherFace k := by
      have h1 : i.val ≠ k.val := fun e => hi (Fin.ext e)
      have h2 : (otherFace k).val ≠ k.val := fun e => otherFace_ne k (Fin.ext e)
      have := i.2; have := k.2; have := (otherFace k).2
      exact Fin.ext (by omega)
    subst e
    rcases Nat.lt_or_ge (otherFace k).val 1 with h | h
    · have e : otherFace k = ⟨0, by omega⟩ := Fin.ext (by show _ = 0; omega)
      have := hS.face_degen_self 0 ⟨0, by omega⟩ (horn.faces (otherFace k) (otherFace_ne k))
      exact (_root_.congrArg (fun j => S.face 0 j _) e).trans this
    · have e : otherFace k = ⟨1, by omega⟩ := Fin.ext (by
        have := (otherFace k).2; show _ = 1; omega)
      have := hS.face_degen_succ 0 ⟨0, by omega⟩ (horn.faces (otherFace k) (otherFace_ne k))
      exact (_root_.congrArg (fun j => S.face 0 j _) e).trans this

/-- The nerve of a groupoid is a Kan complex. -/
def groupoidKan (G : GroupoidData.{u}) : KanFillerProperty (nerve G.toSmallCatData) where
  fill := fun n k horn => match n, k, horn with
    | 0, k, horn => fillPoint (nerve_identities _) k horn
    | m + 1, k, horn =>
      if h0 : k = firstFace (m + 1) then
        match k, h0, horn with | _, rfl, horn => fillFirst horn
      else if hl : k = lastFace (m + 1) then
        match m, k, hl, horn with
        | 0, _, rfl, horn => fillLastTwo horn
        | p + 1, _, rfl, horn => fillLast horn
      else (nerveInnerKan G.toSmallCatData).fill (m + 1) k
        ⟨Nat.pos_of_ne_zero (fun e => h0 (Fin.ext e)), by
          have := k.2
          have h : k.val ≠ m + 2 := fun e => hl (Fin.ext e)
          omega⟩ horn

/-- If the nerve of a category is Kan, every morphism has a right inverse, and so every morphism
is invertible.  So the nerve of the ordered set `0 < 1`, for example, is not Kan. -/
theorem exists_inverse_of_kan (C : SmallCatData.{u}) (K : KanFillerProperty (nerve C))
    {a b : C.Obj} (f : C.Hom a b) : ∃ g : C.Hom b a, C.comp f g = C.id a := by
  let horn : HornData (nerve C) 1 (firstFace 1) :=
    { faces := fun i _ => if i.val = 1 then nerveEdge (C.id a) else nerveEdge f
      compat := by
        intro i j hi hj h
        have hi0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
        have hj2 : j.val < 3 := j.2
        have ei : i.val = 1 := by omega
        have ej : j.val = 2 := by omega
        have e21 : ¬ (2 : Nat) = 1 := by decide
        simp only [ei, ej, e21, if_true, if_false]
        rfl }
  have F := K.fill 1 (firstFace 1) horn
  have h1 : (nerve C).face 1 ⟨1, by omega⟩ F.simplex = nerveEdge (C.id a) :=
    F.face_match ⟨1, by omega⟩ (by decide)
  have h2 : (nerve C).face 1 ⟨2, by omega⟩ F.simplex = nerveEdge f :=
    F.face_match ⟨2, by omega⟩ (by decide)
  revert h1 h2
  generalize F.simplex = σ
  obtain ⟨a', b', f', c', g', ⟨⟩⟩ := σ
  intro h1 h2
  cases h2
  have h3 : (⟨c', C.comp f g', ⟨⟩⟩ : Σ b, C.Hom a b × PUnit) = ⟨a, C.id a, ⟨⟩⟩ :=
    eq_of_heq (Sigma.mk.inj h1).2
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj h3
  exact ⟨g', (Prod.mk.inj (eq_of_heq h4)).1⟩

/-- In dimension at least 2 a horn in the nerve of a groupoid has only one filler. -/
theorem groupoid_filler_unique {m : Nat} {k : Fin (m + 3)}
    (x y : (nerve G.toSmallCatData).obj (m + 2))
    (h : ∀ i, i ≠ k → (nerve _).face (m + 1) i x = (nerve _).face (m + 1) i y) : x = y := by
  by_cases h0 : k = firstFace (m + 1)
  · subst h0
    have n1 : secondFace (m + 1) ≠ firstFace (m + 1) := fun e =>
      absurd (_root_.congrArg Fin.val e) Nat.one_ne_zero
    have n2 : thirdFace m ≠ firstFace (m + 1) := fun e =>
      absurd (_root_.congrArg Fin.val e) (Nat.succ_ne_zero 1)
    refine groupoid_ext_one (h _ n1) ?_
    exact (firstEdge_face (thirdFace m) (Nat.le_refl 2) x).symm.trans
      ((_root_.congrArg firstEdge (h _ n2)).trans (firstEdge_face _ (Nat.le_refl 2) y))
  by_cases h1 : k = secondFace (m + 1)
  · subst h1
    have n2 : thirdFace m ≠ secondFace (m + 1) := fun e =>
      absurd (_root_.congrArg Fin.val e) (show (2 : Nat) ≠ 1 by decide)
    refine nerve_ext_zero (h _ (fun e => h0 e.symm)) ?_
    exact (firstEdge_face (thirdFace m) (Nat.le_refl 2) x).symm.trans
      ((_root_.congrArg firstEdge (h _ n2)).trans (firstEdge_face _ (Nat.le_refl 2) y))
  · exact groupoid_ext_zero_one (h _ (fun e => h0 e.symm)) (h _ (fun e => h1 e.symm))

/-- If isomorphic objects of the groupoid are equal, its nerve is a minimal Kan complex. -/
def groupoidMinimal (G : GroupoidData.{u}) (hG : ∀ {a b : G.Obj}, G.Hom a b → a = b) :
    MinimalKanData (nerve G.toSmallCatData) where
  toKanFillerProperty := groupoidKan G
  minimal := fun n k horn f1 f2 => by
    cases n with
    | zero =>
        have ends : ∀ (z : (nerve G.toSmallCatData).obj 1) (i j : Fin 2),
            (nerve _).face 0 i z = (nerve _).face 0 j z := by
          have key : ∀ (z : (nerve G.toSmallCatData).obj 1) (i : Fin 2),
              (nerve _).face 0 i z = ⟨z.1, ⟨⟩⟩ := by
            rintro ⟨a, b, f, ⟨⟩⟩ ⟨i, hi⟩
            obtain rfl := hG f
            match i, hi with
            | 0, _ => rfl
            | 1, _ => rfl
          exact fun z i j => (key z i).trans (key z j).symm
        have hk := otherFace_ne k
        rw [ends f1.simplex k (otherFace k), ends f2.simplex k (otherFace k),
          f1.face_match _ hk, f2.face_match _ hk]
    | succ m =>
        rw [groupoid_filler_unique f1.simplex f2.simplex fun i hi =>
          (f1.face_match i hi).trans (f2.face_match i hi).symm]

end GroupoidNerve

/-- The statement that the nerve of `G` is Kan: a nerve of `G` with fillers for all horns. -/
structure GroupoidNerveKan.{u_1, u_2} (G : GroupoidData.{u_1}) where
  /-- The nerve of the groupoid. -/
  nerveData : AbstractNerveData.{u_1, u_2} G.toSmallCatData
  /-- Kan filler property of the nerve. -/
  kanProp : KanFillerProperty nerveData.sset

/-- The nerve simplicial set. -/
def GroupoidNerveKan.nerveSSet {G : GroupoidData.{u}} (K : GroupoidNerveKan.{u, v} G) :
    SSetData.{v} := K.nerveData.sset

/-- Every nerve of a groupoid is Kan. -/
def groupoidNerveKan {G : GroupoidData.{u}} (N : AbstractNerveData.{u, v} G.toSmallCatData) :
    GroupoidNerveKan G where
  nerveData := N
  kanProp := N.iso.kan (groupoidKan G)

/-! ### The group with two elements -/

/-- The group with two elements as a groupoid with one object. -/
def signGroupoid : GroupoidData.{0} where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  id_comp := by decide
  comp_id := by decide
  comp_assoc := by decide
  inv := fun a => a
  inv_comp := by decide
  comp_inv := by decide

/-- Its nerve, a model of `K(ℤ/2, 1)`, is a minimal Kan complex. -/
def signNerve_minimal : MinimalKanData (nerve signGroupoid.toSmallCatData) :=
  groupoidMinimal signGroupoid (fun _ => rfl)

/-- It has two different 1-simplices with the same faces, so in a minimal Kan complex a
simplex is not determined by its faces. -/
theorem signNerve_same_faces :
    ∃ x y : (nerve signGroupoid.toSmallCatData).obj 1, x ≠ y ∧
      ∀ i, (nerve _).face 0 i x = (nerve _).face 0 i y := by
  refine ⟨⟨(), (), true, ⟨⟩⟩, ⟨(), (), false, ⟨⟩⟩, fun h => ?_, ?_⟩
  · have h' : true = false :=
      _root_.congrArg (fun z : (nerve signGroupoid.toSmallCatData).obj 1 => z.2.2.1) h
    exact Bool.noConfusion h'
  · rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

/-- The groupoid with two objects and one morphism between any two. -/
def pairGroupoid : GroupoidData.{0} where
  Obj := Bool
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv := fun _ => ()
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Its nerve is a Kan complex in which every simplex is determined by its faces, but it is
not minimal: the two edges out of an object have different ends. -/
theorem pairNerve_not_minimal :
    ¬ Nonempty (MinimalKanData (nerve pairGroupoid.toSmallCatData)) := by
  rintro ⟨M⟩
  let e : Bool → (nerve pairGroupoid.toSmallCatData).obj 1 := fun b => ⟨true, b, (), ⟨⟩⟩
  have h := M.boundary_eq (nerve_identities _) 0 (firstFace 0) (e true) (e false) (by
    rintro ⟨i, hi⟩ hi0
    match i, hi with
    | 0, _ => exact absurd rfl hi0
    | 1, _ => rfl) (firstFace 0)
  have h' : true = false :=
    _root_.congrArg (fun z : (nerve pairGroupoid.toSmallCatData).obj 0 => z.1) h
  exact Bool.noConfusion h'

/-- The right adjoint of `trivialAdjunction` is not the nerve: on the group with two elements
it has one 1-simplex, and the nerve has two. -/
theorem trivialAdjunction_forgets_morphisms :
    ¬ Nonempty (SSetIso (trivialAdjunction.{0}.nerve signGroupoid.toSmallCatData)
      (nerve signGroupoid.toSmallCatData)) := by
  rintro ⟨e⟩
  obtain ⟨x, y, hxy, -⟩ := signNerve_same_faces
  refine hxy ?_
  rw [← e.right_inv 1 x, ← e.right_inv 1 y]
  rfl

/-! ## Summary

We have formalized:
- Path witnesses for the laws of a small category
- Composable chains (n-simplices of the nerve)
- Nerves up to isomorphism, which fill inner horns
- Adjunctions between simplicial sets and small categories
- Groupoid data with inverse laws
- The nerve of a groupoid is Kan, and minimal if isomorphic objects are equal
-/

end NerveRealization
end Homotopy
end Path
end ComputationalPaths
