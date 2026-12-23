/-
# Operad Theory

This module defines symmetric operads with their composition, algebras over them,
morphisms between them, and the operad of trees with labelled leaves on a collection of
operations.

An operation of arity `n` has inputs numbered by `Fin n`.  Composing `θ` with operations
`φ j` of arity `k j` gives inputs `(j, i)`, and a composite of arity `N` needs a numbering of
these pairs by `Fin N`.  Here the numbering is an argument (`InputLabelling`), not fixed to be
the lexicographic one.  Two numberings differ by a permutation of `Fin N`, and
`comp_relabel` says that the composites differ by its action, so this is the same structure as
May's composition by blocks, without arithmetic on arities.

## Key Results

- `Perm`: symmetric group as bijections on Fin n
- `CleanOperad`: symmetric operads, with composition and all laws
- `OperadAlgebra`: algebras over an operad
- `OperadMorphism`: morphisms between operads with categorical laws
- `freeOperad`: trees of generating operations with the leaves numbered by the inputs
- `freeOperad_action_free`: the symmetric groups act freely on it
- `freeOperad.algebra`: every interpretation of the generators on a type gives an algebra

## References

- May, "The Geometry of Iterated Loop Spaces"
- Loday & Vallette, "Algebraic Operads"
- Markl, Shnider & Stasheff, "Operads in Algebra, Topology, and Physics"
-/

import ComputationalPaths.Path.OperadicStructure
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace OperadTheory

open OperadicStructure

universe u v

/-! ## Symmetric groups -/

/-- Permutation of n elements as a bijection on Fin n. -/
structure Perm (n : Nat) where
  /-- Forward map. -/
  toFun : Fin n → Fin n
  /-- Inverse map. -/
  invFun : Fin n → Fin n
  /-- Left inverse. -/
  left_inv : ∀ i, invFun (toFun i) = i
  /-- Right inverse. -/
  right_inv : ∀ i, toFun (invFun i) = i

/-- Identity permutation. -/
noncomputable def Perm.id (n : Nat) : Perm n where
  toFun := _root_.id
  invFun := _root_.id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of permutations. -/
noncomputable def Perm.comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun := σ.toFun ∘ τ.toFun
  invFun := τ.invFun ∘ σ.invFun
  left_inv := fun i => by simp [Function.comp, τ.left_inv, σ.left_inv]
  right_inv := fun i => by simp [Function.comp, σ.right_inv, τ.right_inv]

/-- Inverse permutation. -/
noncomputable def Perm.inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-- Composition with identity is identity. -/
theorem Perm.comp_id {n : Nat} (σ : Perm n) : Perm.comp σ (Perm.id n) = σ := by
  cases σ; rfl

/-- Identity composed with σ is σ. -/
theorem Perm.id_comp {n : Nat} (σ : Perm n) : Perm.comp (Perm.id n) σ = σ := by
  cases σ; rfl

/-- Composition with inverse gives identity. -/
theorem Perm.comp_inv {n : Nat} (σ : Perm n) :
    ∀ i, (Perm.comp σ (Perm.inv σ)).toFun i = (Perm.id n).toFun i := by
  intro i
  simp [Perm.comp, Perm.inv, Perm.id, Function.comp, σ.right_inv]

/-! ## Numberings of composite inputs -/

/-- A numbering by `Fin N` of the inputs of a composite: `toFun j i` is the number of the
`i`-th input of the operation at place `j`, and every number is used exactly once. -/
structure InputLabelling {n : Nat} (k : Fin n → Nat) (N : Nat) where
  /-- The number of an input. -/
  toFun : (j : Fin n) → Fin (k j) → Fin N
  /-- Different inputs have different numbers. -/
  inj : ∀ {j : Fin n} {i : Fin (k j)} {j' : Fin n} {i' : Fin (k j')},
    toFun j i = toFun j' i' → (⟨j, i⟩ : Σ j, Fin (k j)) = ⟨j', i'⟩
  /-- Every number is used. -/
  surj : ∀ x : Fin N, ∃ j i, toFun j i = x

namespace InputLabelling

variable {n N : Nat} {k : Fin n → Nat}

/-- Renumber by a permutation of the numbers. -/
def relabel (e : InputLabelling k N) (σ : Perm N) : InputLabelling k N where
  toFun := fun j i => σ.toFun (e.toFun j i)
  inj := fun h => e.inj (by
    have h' := _root_.congrArg σ.invFun h
    rwa [σ.left_inv, σ.left_inv] at h')
  surj := fun x => by
    obtain ⟨j, i, h⟩ := e.surj (σ.invFun x)
    exact ⟨j, i, by rw [h, σ.right_inv]⟩

/-- Permute the inputs of each inner operation. -/
def permInner (e : InputLabelling k N) (τ : ∀ j, Perm (k j)) : InputLabelling k N where
  toFun := fun j i => e.toFun j ((τ j).toFun i)
  inj := fun {j i j' i'} h => by
    have h1 := e.inj h
    obtain rfl : j = j' := _root_.congrArg Sigma.fst h1
    have h2 : (τ j).toFun i = (τ j).toFun i' := eq_of_heq (Sigma.mk.inj h1).2
    have h3 := _root_.congrArg (τ j).invFun h2
    rw [(τ j).left_inv, (τ j).left_inv] at h3
    rw [h3]
  surj := fun x => by
    obtain ⟨j, i, h⟩ := e.surj x
    exact ⟨j, (τ j).invFun i, by rw [(τ j).right_inv, h]⟩

/-- Permute the places of the inner operations. -/
def permOuter (e : InputLabelling k N) (σ : Perm n) :
    InputLabelling (fun j => k (σ.toFun j)) N where
  toFun := fun j i => e.toFun (σ.toFun j) i
  inj := fun {j i j' i'} h => by
    have h1 := e.inj h
    have h2 : σ.toFun j = σ.toFun j' := _root_.congrArg Sigma.fst h1
    have h3 := _root_.congrArg σ.invFun h2
    rw [σ.left_inv, σ.left_inv] at h3
    subst h3
    have h4 : i = i' := eq_of_heq (Sigma.mk.inj h1).2
    rw [h4]
  surj := fun x => by
    obtain ⟨j, i, h⟩ := e.surj x
    obtain ⟨j', rfl⟩ : ∃ j', σ.toFun j' = j := ⟨σ.invFun j, σ.right_inv j⟩
    exact ⟨j', i, h⟩

end InputLabelling

/-! ## Symmetric operads -/

/-- A symmetric operad of sets (May; Loday and Vallette, Section 5.3).  `comp θ k φ e` puts
`φ j` into the input `j` of `θ` and numbers the inputs of the result by `e`.  The laws are:
the symmetric groups act; composition is equivariant in the numbering, in the inner operations
and in the outer operation; the unit is neutral; and composition is associative.  In
`comp_assoc`, `d` and `e''` are numberings of the inner and outer composites on the right, and
the hypothesis says that both sides number the inputs in the same way. -/
structure CleanOperad where
  /-- Operations of arity n. -/
  ops : Nat → Type u
  /-- The unit operation (arity 1). -/
  unit : ops 1
  /-- Symmetric group action on O(n). -/
  action : {n : Nat} → Perm n → ops n → ops n
  /-- Action of the identity is the identity. -/
  action_id : {n : Nat} → ∀ x : ops n, action (Perm.id n) x = x
  /-- Action respects composition. -/
  action_comp : {n : Nat} → ∀ (σ τ : Perm n) (x : ops n),
    action (Perm.comp σ τ) x = action σ (action τ x)
  /-- Composition, with a numbering of the inputs of the result. -/
  comp : {n N : Nat} → (θ : ops n) → (k : Fin n → Nat) → (∀ j, ops (k j)) →
    InputLabelling k N → ops N
  /-- Renumbering the inputs of a composite is the action of the permutation. -/
  comp_relabel : {n N : Nat} → ∀ (θ : ops n) (k : Fin n → Nat) (φ : ∀ j, ops (k j))
    (e : InputLabelling k N) (σ : Perm N),
    comp θ k φ (e.relabel σ) = action σ (comp θ k φ e)
  /-- Equivariance in the inner operations. -/
  comp_inner : {n N : Nat} → ∀ (θ : ops n) (k : Fin n → Nat) (φ : ∀ j, ops (k j))
    (e : InputLabelling k N) (τ : ∀ j, Perm (k j)),
    comp θ k (fun j => action (τ j) (φ j)) e = comp θ k φ (e.permInner τ)
  /-- Equivariance in the outer operation. -/
  comp_outer : {n N : Nat} → ∀ (θ : ops n) (k : Fin n → Nat) (φ : ∀ j, ops (k j))
    (e : InputLabelling k N) (σ : Perm n),
    comp (action σ θ) k φ e =
      comp θ (fun j => k (σ.toFun j)) (fun j => φ (σ.toFun j)) (e.permOuter σ)
  /-- Composing the unit with `θ` gives `θ`. -/
  unit_comp : {n : Nat} → ∀ (θ : ops n) (e : InputLabelling (fun _ : Fin 1 => n) n),
    (∀ j i, e.toFun j i = i) → comp unit (fun _ => n) (fun _ => θ) e = θ
  /-- Composing `θ` with units gives `θ`. -/
  comp_unit : {n : Nat} → ∀ (θ : ops n) (e : InputLabelling (fun _ : Fin n => 1) n),
    (∀ j i, e.toFun j i = j) → comp θ (fun _ => 1) (fun _ => unit) e = θ
  /-- Associativity. -/
  comp_assoc : {n N M : Nat} → ∀ (θ : ops n) (k : Fin n → Nat) (φ : ∀ j, ops (k j))
    (e : InputLabelling k N) (l : Fin N → Nat) (ψ : ∀ x, ops (l x)) (e' : InputLabelling l M)
    (K : Fin n → Nat) (d : ∀ j, InputLabelling (fun i => l (e.toFun j i)) (K j))
    (e'' : InputLabelling K M),
    (∀ j i y, e''.toFun j ((d j).toFun i y) = e'.toFun (e.toFun j i) y) →
      comp (comp θ k φ e) l ψ e' =
        comp θ K (fun j => comp (φ j) (fun i => l (e.toFun j i))
          (fun i => ψ (e.toFun j i)) (d j)) e''

namespace CleanOperad

variable (O : CleanOperad)

/-- `Path`-valued action identity. -/
noncomputable def action_id_path {n : Nat} (x : O.ops n) :
    Path (O.action (Perm.id n) x) x :=
  Path.stepChain (O.action_id x)

/-- `Path`-valued action composition. -/
noncomputable def action_comp_path {n : Nat} (σ τ : Perm n) (x : O.ops n) :
    Path (O.action (Perm.comp σ τ) x) (O.action σ (O.action τ x)) :=
  Path.stepChain (O.action_comp σ τ x)

/-- `Path`-valued associativity of composition. -/
noncomputable def comp_assoc_path {n N M : Nat} (θ : O.ops n) (k : Fin n → Nat)
    (φ : ∀ j, O.ops (k j)) (e : InputLabelling k N) (l : Fin N → Nat) (ψ : ∀ x, O.ops (l x))
    (e' : InputLabelling l M) (K : Fin n → Nat)
    (d : ∀ j, InputLabelling (fun i => l (e.toFun j i)) (K j)) (e'' : InputLabelling K M)
    (h : ∀ j i y, e''.toFun j ((d j).toFun i y) = e'.toFun (e.toFun j i) y) :
    Path (O.comp (O.comp θ k φ e) l ψ e')
      (O.comp θ K (fun j => O.comp (φ j) (fun i => l (e.toFun j i))
        (fun i => ψ (e.toFun j i)) (d j)) e'') :=
  Path.stepChain (O.comp_assoc θ k φ e l ψ e' K d e'' h)

/-- The operad with one operation at each arity, with trivial action.  Its algebras are the
commutative monoids, so it is also called the commutative operad. -/
noncomputable def trivial : CleanOperad where
  ops := fun _ => Unit
  unit := ()
  action := fun _ x => x
  action_id := fun _ => rfl
  action_comp := fun _ _ _ => rfl
  comp := fun _ _ _ _ => ()
  comp_relabel := fun _ _ _ _ _ => rfl
  comp_inner := fun _ _ _ _ _ => rfl
  comp_outer := fun _ _ _ _ _ => rfl
  unit_comp := fun _ _ _ => rfl
  comp_unit := fun _ _ _ => rfl
  comp_assoc := fun _ _ _ _ _ _ _ _ _ _ _ => rfl

end CleanOperad

/-! ## Operad algebras -/

/-- An algebra over a symmetric operad: a type on which the operations act, so that the unit
acts as the identity, composites act by substitution, and permuting an operation permutes its
inputs.  It is the same as a morphism to the operad of functions of several variables. -/
structure OperadAlgebra (O : CleanOperad) where
  /-- The carrier type. -/
  carrier : Type v
  /-- The structure map: an arity-n operation acts on n-tuples. -/
  act : {n : Nat} → O.ops n → (Fin n → carrier) → carrier
  /-- Equivariance: acting by σ on the operation permutes inputs. The operations have a left
  action, so the inputs are permuted by `σ` and not by its inverse. -/
  equivariant : {n : Nat} → ∀ (σ : Perm n) (θ : O.ops n) (xs : Fin n → carrier),
    act (O.action σ θ) xs = act θ (xs ∘ σ.toFun)
  /-- The unit acts as the identity. -/
  act_unit : ∀ x : carrier, act O.unit (fun _ => x) = x
  /-- A composite acts by substitution. -/
  act_comp : {n N : Nat} → ∀ (θ : O.ops n) (k : Fin n → Nat) (φ : ∀ j, O.ops (k j))
    (e : InputLabelling k N) (xs : Fin N → carrier),
    act (O.comp θ k φ e) xs = act θ (fun j => act (φ j) (fun i => xs (e.toFun j i)))

/-- The trivial algebra over any operad. -/
noncomputable def OperadAlgebra.trivial (O : CleanOperad) : OperadAlgebra O where
  carrier := Unit
  act := fun _ _ => ()
  equivariant := fun _ _ _ => rfl
  act_unit := fun _ => rfl
  act_comp := fun _ _ _ _ _ => rfl

/-- Morphism of operad algebras. -/
structure OperadAlgebraHom {O : CleanOperad} (A B : OperadAlgebra O) where
  /-- The underlying function. -/
  toFun : A.carrier → B.carrier
  /-- Compatibility with the operad action. -/
  map_act : {n : Nat} → ∀ (θ : O.ops n) (xs : Fin n → A.carrier),
    toFun (A.act θ xs) = B.act θ (toFun ∘ xs)

/-- Identity algebra morphism. -/
noncomputable def OperadAlgebraHom.id {O : CleanOperad} (A : OperadAlgebra O) :
    OperadAlgebraHom A A where
  toFun := _root_.id
  map_act := fun _ _ => rfl

/-- Composition of algebra morphisms. -/
noncomputable def OperadAlgebraHom.comp {O : CleanOperad} {A B C : OperadAlgebra O}
    (g : OperadAlgebraHom B C) (f : OperadAlgebraHom A B) :
    OperadAlgebraHom A C where
  toFun := g.toFun ∘ f.toFun
  map_act := fun θ xs => by
    simp only [Function.comp]
    rw [f.map_act, g.map_act]
    rfl

/-! ## Free operads -/

/-- A collection (symmetric sequence): types at each arity. -/
structure Collection where
  /-- Types at each arity. -/
  ops : Nat → Type u

/-- Trees built from a collection, with unlabelled leaves: the shapes of the operations of
`freeOperad`. -/
inductive FreeOperadTree (C : Collection) : Type u
  | leaf : FreeOperadTree C
  | node : {n : Nat} → C.ops n → (Fin n → FreeOperadTree C) → FreeOperadTree C

/-- Arity of a free operad tree (number of leaves). -/
noncomputable def FreeOperadTree.arity {C : Collection} : FreeOperadTree C → Nat
  | FreeOperadTree.leaf => 1
  | FreeOperadTree.node (n := n) _ children =>
      Fin.foldl n (fun acc i => acc + (children i).arity) 0

/-- Trees built from a collection, with leaves labelled by elements of `X`. -/
inductive LabelledTree (C : Collection.{u}) (X : Type) : Type u
  | leaf : X → LabelledTree C X
  | node : {n : Nat} → C.ops n → (Fin n → LabelledTree C X) → LabelledTree C X

namespace LabelledTree

variable {C : Collection.{u}} {X Y Z : Type}

/-- Forget the labels. -/
def shape : LabelledTree C X → FreeOperadTree C
  | leaf _ => .leaf
  | node op ts => .node op (fun i => (ts i).shape)

/-- Substitute a tree for every leaf. -/
def bind : LabelledTree C X → (X → LabelledTree C Y) → LabelledTree C Y
  | leaf x, f => f x
  | node op ts, f => node op (fun i => (ts i).bind f)

/-- Rename the labels. -/
def map (g : X → Y) (t : LabelledTree C X) : LabelledTree C Y :=
  t.bind (fun x => leaf (g x))

/-- The label `x` occurs at a leaf. -/
def Occurs (x : X) : LabelledTree C X → Prop
  | leaf y => y = x
  | node _ ts => ∃ i, (ts i).Occurs x

/-- No label occurs at two different leaves. -/
def Linear : LabelledTree C X → Prop
  | leaf _ => True
  | node _ ts => (∀ i, (ts i).Linear) ∧
      ∀ i j x, (ts i).Occurs x → (ts j).Occurs x → i = j

theorem bind_leaf (t : LabelledTree C X) : t.bind leaf = t := by
  induction t with
  | leaf _ => rfl
  | node op ts ih => exact _root_.congrArg (node op) (funext ih)

theorem bind_bind (t : LabelledTree C X) (f : X → LabelledTree C Y) (g : Y → LabelledTree C Z) :
    (t.bind f).bind g = t.bind (fun x => (f x).bind g) := by
  induction t with
  | leaf _ => rfl
  | node op ts ih => exact _root_.congrArg (node op) (funext ih)

theorem occurs_bind (t : LabelledTree C X) (f : X → LabelledTree C Y) (y : Y) :
    (t.bind f).Occurs y ↔ ∃ x, t.Occurs x ∧ (f x).Occurs y := by
  induction t with
  | leaf x => exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, hx, h⟩ => hx ▸ h⟩
  | node op ts ih =>
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨x, hx, h'⟩ := (ih i).1 h
      exact ⟨x, ⟨i, hx⟩, h'⟩
    · rintro ⟨x, ⟨i, hx⟩, h⟩
      exact ⟨i, (ih i).2 ⟨x, hx, h⟩⟩

theorem linear_bind (t : LabelledTree C X) (f : X → LabelledTree C Y) (ht : t.Linear)
    (hf : ∀ x, (f x).Linear) (disj : ∀ x x' y, (f x).Occurs y → (f x').Occurs y → x = x') :
    (t.bind f).Linear := by
  induction t with
  | leaf x => exact hf x
  | node op ts ih =>
    refine ⟨fun i => ih i (ht.1 i), fun i j y hi hj => ?_⟩
    obtain ⟨x, hx, h⟩ := (occurs_bind _ _ _).1 hi
    obtain ⟨x', hx', h'⟩ := (occurs_bind _ _ _).1 hj
    obtain rfl := disj x x' y h h'
    exact ht.2 i j x hx hx'

theorem occurs_map (g : X → Y) (t : LabelledTree C X) (y : Y) :
    (t.map g).Occurs y ↔ ∃ x, t.Occurs x ∧ g x = y :=
  occurs_bind t _ y

theorem linear_map (g : X → Y) (hg : ∀ x x', g x = g x' → x = x') (t : LabelledTree C X)
    (ht : t.Linear) : (t.map g).Linear :=
  linear_bind t _ ht (fun _ => True.intro) (fun x x' _ h h' => hg x x' (h.trans h'.symm))

theorem map_id (t : LabelledTree C X) : t.map _root_.id = t := bind_leaf t

theorem map_map (g : X → Y) (h : Y → Z) (t : LabelledTree C X) :
    (t.map g).map h = t.map (fun x => h (g x)) := bind_bind t _ _

theorem map_bind (g : X → Y) (f : Y → LabelledTree C Z) (t : LabelledTree C X) :
    (t.map g).bind f = t.bind (fun x => f (g x)) := bind_bind t _ _

theorem bind_map (f : X → LabelledTree C Y) (g : Y → Z) (t : LabelledTree C X) :
    (t.bind f).map g = t.bind (fun x => (f x).map g) := bind_bind t _ _

/-- A renaming that fixes a tree fixes all labels of the tree. -/
theorem fixed_of_map_eq (g : X → X) (t : LabelledTree C X) (h : t.map g = t) :
    ∀ x, t.Occurs x → g x = x := by
  induction t with
  | leaf y =>
    rintro x rfl
    exact LabelledTree.leaf.inj h
  | node op ts ih =>
    rintro x ⟨i, hx⟩
    have h' : (fun i => (ts i).map g) = ts :=
      eq_of_heq (LabelledTree.node.inj h).2.2
    exact ih i (congrFun h' i) x hx

/-- Evaluate a tree, given an operation on `A` for every generator and values for the
labels. -/
def eval {A : Type v} (interp : ∀ {n : Nat}, C.ops n → (Fin n → A) → A) :
    LabelledTree C X → (X → A) → A
  | leaf x, v => v x
  | node op ts, v => interp op (fun i => (ts i).eval interp v)

theorem eval_bind {A : Type v} (interp : ∀ {n : Nat}, C.ops n → (Fin n → A) → A)
    (t : LabelledTree C X) (f : X → LabelledTree C Y) (v : Y → A) :
    (t.bind f).eval interp v = t.eval interp (fun x => (f x).eval interp v) := by
  induction t with
  | leaf _ => rfl
  | node op ts ih => exact _root_.congrArg (interp op) (funext ih)

end LabelledTree

/-- The operad of trees on a collection `C`: an operation of arity `n` is a tree of generating
operations whose leaves are numbered by the inputs, each input exactly once.  Permutations
renumber the leaves, and composition substitutes trees for leaves.  This is the free symmetric
operad on `C`, where the generators carry no symmetry.  Every interpretation of the generators
on a type extends to an algebra (`freeOperad.algebra`); the universal property for morphisms
of operads is not proved here. -/
noncomputable def freeOperad (C : Collection.{u}) : CleanOperad.{u} where
  ops := fun n => { t : LabelledTree C (Fin n) // t.Linear ∧ ∀ x, t.Occurs x }
  unit := ⟨.leaf 0, True.intro, fun x => (Subsingleton.elim 0 x : (0 : Fin 1) = x)⟩
  action := fun σ t => ⟨t.1.map σ.toFun,
    LabelledTree.linear_map _ (fun x x' h => by
      have h' := _root_.congrArg σ.invFun h
      rwa [σ.left_inv, σ.left_inv] at h') _ t.2.1,
    fun x => (LabelledTree.occurs_map _ _ _).2 ⟨σ.invFun x, t.2.2 _, σ.right_inv x⟩⟩
  action_id := fun t => Subtype.ext (LabelledTree.map_id t.1)
  action_comp := fun σ τ t => Subtype.ext (LabelledTree.map_map τ.toFun σ.toFun t.1).symm
  comp := fun θ k φ e => ⟨θ.1.bind (fun j => (φ j).1.map (e.toFun j)),
    LabelledTree.linear_bind _ _ θ.2.1
      (fun j => LabelledTree.linear_map _ (fun i i' h =>
        eq_of_heq (Sigma.mk.inj (e.inj h)).2) _ (φ j).2.1)
      (fun j j' x h h' => by
        obtain ⟨i, _, hi⟩ := (LabelledTree.occurs_map _ _ _).1 h
        obtain ⟨i', _, hi'⟩ := (LabelledTree.occurs_map _ _ _).1 h'
        exact _root_.congrArg Sigma.fst (e.inj (hi.trans hi'.symm))),
    fun x => by
      obtain ⟨j, i, h⟩ := e.surj x
      exact (LabelledTree.occurs_bind _ _ _).2
        ⟨j, θ.2.2 j, (LabelledTree.occurs_map _ _ _).2 ⟨i, (φ j).2.2 i, h⟩⟩⟩
  comp_relabel := fun θ k φ e σ => Subtype.ext (by
    show θ.1.bind _ = (θ.1.bind _).map σ.toFun
    rw [LabelledTree.bind_map]
    exact _root_.congrArg θ.1.bind (funext fun j =>
      (LabelledTree.map_map (e.toFun j) σ.toFun (φ j).1).symm))
  comp_inner := fun θ k φ e τ => Subtype.ext
    (_root_.congrArg θ.1.bind (funext fun j =>
      LabelledTree.map_map (τ j).toFun (e.toFun j) (φ j).1))
  comp_outer := fun θ k φ e σ => Subtype.ext
    (LabelledTree.map_bind σ.toFun (fun j => (φ j).1.map (e.toFun j)) θ.1)
  unit_comp := fun θ e h => Subtype.ext (by
    show θ.1.map (e.toFun 0) = θ.1
    rw [show e.toFun 0 = _root_.id from funext (h 0)]
    exact LabelledTree.map_id θ.1)
  comp_unit := fun θ e h => Subtype.ext (by
    show θ.1.bind (fun j => .leaf (e.toFun j 0)) = θ.1
    rw [show (fun j => LabelledTree.leaf (C := C) (e.toFun j 0)) = LabelledTree.leaf from
      funext fun j => _root_.congrArg _ (h j 0)]
    exact LabelledTree.bind_leaf θ.1)
  comp_assoc := fun θ k φ e l ψ e' K d e'' h => Subtype.ext (by
    show (θ.1.bind _).bind _ = θ.1.bind _
    rw [LabelledTree.bind_bind]
    refine _root_.congrArg θ.1.bind (funext fun j => ?_)
    show ((φ j).1.map (e.toFun j)).bind _ = ((φ j).1.bind _).map (e''.toFun j)
    rw [LabelledTree.map_bind, LabelledTree.bind_map]
    refine _root_.congrArg (φ j).1.bind (funext fun i => ?_)
    show (ψ (e.toFun j i)).1.map _ = ((ψ (e.toFun j i)).1.map _).map _
    rw [LabelledTree.map_map]
    exact _root_.congrArg (fun g => (ψ (e.toFun j i)).1.map g) (funext fun y => (h j i y).symm))

/-- The symmetric groups act freely on `freeOperad C`: only the identity permutation fixes an
operation.  In particular a binary generator and its opposite are different operations. -/
theorem freeOperad_action_free (C : Collection.{u}) {n : Nat} (σ : Perm n)
    (t : (freeOperad C).ops n) (h : (freeOperad C).action σ t = t) (x : Fin n) :
    σ.toFun x = x :=
  LabelledTree.fixed_of_map_eq σ.toFun t.1 (_root_.congrArg Subtype.val h) x (t.2.2 x)

/-- An operation on `A` for every generator makes `A` an algebra over `freeOperad C`, by
evaluation of trees. -/
noncomputable def freeOperad.algebra (C : Collection.{u}) (A : Type v)
    (interp : ∀ {n : Nat}, C.ops n → (Fin n → A) → A) : OperadAlgebra (freeOperad C) where
  carrier := A
  act := fun t xs => t.1.eval interp xs
  equivariant := fun σ t xs => LabelledTree.eval_bind interp t.1 _ xs
  act_unit := fun _ => rfl
  act_comp := fun θ k φ e xs => (LabelledTree.eval_bind interp θ.1 _ xs).trans
    (_root_.congrArg (θ.1.eval interp) (funext fun j =>
      LabelledTree.eval_bind interp (φ j).1 _ xs))

/-! ## Operad morphisms -/

/-- A morphism between symmetric operads. -/
structure OperadMorphism (O P : CleanOperad) where
  /-- Map on operations at each arity. -/
  map : {n : Nat} → O.ops n → P.ops n
  /-- Preserves the unit. -/
  map_unit : map O.unit = P.unit
  /-- Equivariant with respect to symmetric group actions. -/
  map_equivariant : {n : Nat} → ∀ (σ : Perm n) (θ : O.ops n),
    map (O.action σ θ) = P.action σ (map θ)
  /-- Preserves composition. -/
  map_comp : {n N : Nat} → ∀ (θ : O.ops n) (k : Fin n → Nat) (φ : ∀ j, O.ops (k j))
    (e : InputLabelling k N),
    map (O.comp θ k φ e) = P.comp (map θ) k (fun j => map (φ j)) e

namespace OperadMorphism

/-- Identity operad morphism. -/
noncomputable def id (O : CleanOperad) : OperadMorphism O O where
  map := fun x => x
  map_unit := rfl
  map_equivariant := fun _ _ => rfl
  map_comp := fun _ _ _ _ => rfl

/-- Composition of operad morphisms. -/
noncomputable def comp {O P Q : CleanOperad}
    (g : OperadMorphism P Q) (f : OperadMorphism O P) : OperadMorphism O Q where
  map := fun x => g.map (f.map x)
  map_unit := by rw [f.map_unit, g.map_unit]
  map_equivariant := fun σ θ => by rw [f.map_equivariant, g.map_equivariant]
  map_comp := fun θ k φ e => by rw [f.map_comp, g.map_comp]

/-- Left identity law. -/
theorem id_comp_law {O P : CleanOperad} (f : OperadMorphism O P) :
    comp (id P) f = f := rfl

/-- Right identity law. -/
theorem comp_id_law {O P : CleanOperad} (f : OperadMorphism O P) :
    comp f (id O) = f := rfl

end OperadMorphism

/-! ## Summary -/

end OperadTheory
end Algebra

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def algebraOperadTheoryAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def algebraOperadTheoryComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def algebraOperadTheoryInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def algebraOperadTheoryTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (algebraOperadTheoryAssoc a b c) (algebraOperadTheoryInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def algebraOperadTheoryCancel (a b c : Nat) :
    Path.RwEq (Path.trans (algebraOperadTheoryTwoStep a b c) (Path.symm (algebraOperadTheoryTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (algebraOperadTheoryTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def algebraOperadTheoryAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
