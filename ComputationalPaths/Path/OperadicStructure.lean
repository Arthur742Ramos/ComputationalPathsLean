/-
# Operadic Structure on Loop Spaces

This module defines nonsymmetric operads and their algebras, with the unit and
associativity laws.  The operad `binaryTreeOperad` of planar binary trees under grafting
acts on loops by concatenation in the order that a tree prescribes.

`binaryTreeOperad` is the free operad on one binary operation: the two trees with three
leaves are different operations.  The associative operad, with one operation in each
arity, is `associativeOperad`.  Counting leaves is the map from the first to the second,
and since concatenation of raw loops is strictly associative, the action on loops factors
through it.

## Key Results

- `Operad`, `OperadAction`: nonsymmetric operads and their algebras
- `binaryTreeOperad`: the operad of planar binary trees
- `associativeOperad`: the associative operad, and its action `loopAssociativeAction` on loops
- `binaryTreeOperad_not_associative`: two trees of the same arity can differ
- `loopOperadAction`: action on loop spaces by concatenation
- `loop_action_factors`: that action only depends on the number of leaves
- `associahedron_k4`: the 3-cell between the two routes around the pentagon, for loops

## References

- Stasheff, "Homotopy Associativity of H-Spaces"
- Leinster, "Higher Operads, Higher Categories"
- Mac Lane, "Categories for the Working Mathematician"
-/

import ComputationalPaths.Path.Homotopy.LoopSpaceAlgebra
import ComputationalPaths.Path.HigherCoherenceDerived
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace OperadicStructure

universe u v

/-! ## Length-Indexed Vectors -/

/-- Length-indexed vectors used to feed operadic inputs. -/
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (Nat.succ n)

namespace Vec

variable {α : Type u}

/-- Singleton vector. -/
noncomputable def singleton (x : α) : Vec α 1 :=
  Vec.cons x Vec.nil

/-- Convenience constructor for length-2 vectors. -/
noncomputable def of2 (a b : α) : Vec α 2 :=
  Vec.cons a (Vec.cons b Vec.nil)

/-- Convenience constructor for length-3 vectors. -/
noncomputable def of3 (a b c : α) : Vec α 3 :=
  Vec.cons a (Vec.cons b (Vec.cons c Vec.nil))

/-- Convenience constructor for length-4 vectors. -/
noncomputable def of4 (a b c d : α) : Vec α 4 :=
  Vec.cons a (Vec.cons b (Vec.cons c (Vec.cons d Vec.nil)))

/-- Change the stated length of a vector. -/
def castLength {m n : Nat} (h : m = n) (xs : Vec α m) : Vec α n :=
  h ▸ xs

/-- Split a vector at a fixed length. -/
noncomputable def split : {m n : Nat} → Vec α (m + n) → Vec α m × Vec α n
  | 0, n, xs => (Vec.nil, castLength (Nat.zero_add n) xs)
  | Nat.succ m, n, xs =>
      match castLength (Nat.succ_add m n) xs with
      | Vec.cons x xs'' =>
          let (xs1, xs2) := split (m := m) (n := n) xs''
          (Vec.cons x xs1, xs2)

/-- The entries of a vector, as a list. -/
def toList : {n : Nat} → Vec α n → List α
  | _, nil => []
  | _, cons x xs => x :: toList xs

/-- Apply a function to every entry. -/
def map {β : Type v} (f : α → β) : {n : Nat} → Vec α n → Vec β n
  | _, nil => nil
  | _, cons x xs => cons (f x) (map f xs)

/-- The vector with every entry equal to `x`. -/
def replicate (x : α) : (n : Nat) → Vec α n
  | 0 => nil
  | n + 1 => cons x (replicate x n)

theorem length_toList : {n : Nat} → (xs : Vec α n) → xs.toList.length = n
  | _, nil => rfl
  | _, cons _ xs => _root_.congrArg Nat.succ (length_toList xs)

/-- A vector is determined by its list of entries. -/
theorem ext_toList : {n : Nat} → {xs ys : Vec α n} → xs.toList = ys.toList → xs = ys
  | _, nil, nil, _ => rfl
  | _, cons x xs, cons y ys, h => by
      have h' := List.cons.inj h
      rw [h'.1, ext_toList (xs := xs) (ys := ys) h'.2]

theorem toList_castLength {m n : Nat} (h : m = n) (xs : Vec α m) :
    (castLength h xs).toList = xs.toList := by
  subst h
  rfl

theorem toList_map {β : Type v} (f : α → β) : {n : Nat} → (xs : Vec α n) →
    (xs.map f).toList = xs.toList.map f
  | _, nil => rfl
  | _, cons x xs => _root_.congrArg (f x :: ·) (toList_map f xs)

theorem toList_replicate (x : α) : (n : Nat) → (replicate x n).toList = List.replicate n x
  | 0 => rfl
  | n + 1 => _root_.congrArg (x :: ·) (toList_replicate x n)

/-- The two parts of a split vector give back its entries. -/
theorem toList_split : {m n : Nat} → (xs : Vec α (m + n)) →
    xs.split.1.toList ++ xs.split.2.toList = xs.toList
  | 0, n, xs => toList_castLength (Nat.zero_add n) xs
  | Nat.succ m, n, xs => by
      rw [← toList_castLength (Nat.succ_add m n) xs]
      unfold split
      generalize castLength (Nat.succ_add m n) xs = ys
      cases ys with
      | cons y ys => exact _root_.congrArg (y :: ·) (toList_split ys)

/-- The parts of a split vector are determined by a decomposition of its entries. -/
theorem split_eq {m n : Nat} {xs : Vec α (m + n)} {ys : Vec α m} {zs : Vec α n}
    (h : xs.toList = ys.toList ++ zs.toList) : xs.split = (ys, zs) := by
  have h' : xs.split.1.toList ++ xs.split.2.toList = ys.toList ++ zs.toList :=
    (toList_split xs).trans h
  have hl : xs.split.1.toList.length = ys.toList.length := by
    rw [length_toList, length_toList]
  have h2 := List.append_inj h' hl
  exact Prod.ext (ext_toList h2.1) (ext_toList h2.2)

theorem split_map {β : Type v} (f : α → β) {m n : Nat} (xs : Vec α (m + n)) :
    (xs.map f).split = (xs.split.1.map f, xs.split.2.map f) := by
  apply split_eq
  rw [toList_map, toList_map, toList_map, ← List.map_append, toList_split]

end Vec

/-! ## Operads -/

/-- A nonsymmetric operad (May; Leinster, Section 2.2): operations with an arity, a unit, and
grafting of operations into the inputs of an operation.  The laws are stated through lists of
entries, so that no change of arity has to be named: grafting adds up the arities, the unit is
neutral on both sides, and grafting is associative. -/
structure Operad (Op : Type u) where
  /-- Arity of each operation. -/
  arity : Op → Nat
  /-- Unit operation. -/
  unit : Op
  /-- Operadic grafting (substitution). -/
  graft : (f : Op) → Vec Op (arity f) → Op
  /-- The unit has one input. -/
  arity_unit : arity unit = 1
  /-- The arity of a graft is the sum of the arities. -/
  arity_graft : ∀ (f : Op) (gs : Vec Op (arity f)),
    arity (graft f gs) = (gs.toList.map arity).sum
  /-- Grafting `g` into the unit gives `g`. -/
  graft_unit_left : ∀ (gs : Vec Op (arity unit)) (g : Op), gs.toList = [g] → graft unit gs = g
  /-- Grafting units into `f` gives `f`. -/
  graft_unit_right : ∀ f : Op, graft f (Vec.replicate unit (arity f)) = f
  /-- Associativity.  `B` lists operations together with operations to graft into them, and
  `hs` is the concatenation of the inner lists. -/
  graft_assoc : ∀ (f : Op) (B : Vec (Σ g : Op, Vec Op (arity g)) (arity f))
    (hs : Vec Op (arity (graft f (B.map Sigma.fst)))),
    hs.toList = B.toList.flatMap (fun b => b.2.toList) →
      graft (graft f (B.map Sigma.fst)) hs = graft f (B.map fun b => graft b.1 b.2)

/-! ## Planar binary trees -/

/-- Planar binary trees encoding parenthesizations. -/
inductive AssocTree : Type u
  | leaf : AssocTree
  | node : AssocTree → AssocTree → AssocTree

/-- Number of leaves in a parenthesization tree. -/
noncomputable def AssocTree.arity : AssocTree → Nat
  | AssocTree.leaf => 1
  | AssocTree.node t1 t2 => AssocTree.arity t1 + AssocTree.arity t2

/-- Operadic operations are parenthesization trees. -/
abbrev BinaryTreeOp := AssocTree

/-- Unit operation (single leaf). -/
noncomputable def BinaryTreeOp.unit : BinaryTreeOp :=
  AssocTree.leaf

/-- Graft operations into the leaves of a parenthesization tree. -/
noncomputable def BinaryTreeOp.graft :
    (op : BinaryTreeOp) → Vec BinaryTreeOp (AssocTree.arity op) → BinaryTreeOp
  | AssocTree.leaf, Vec.cons op Vec.nil => op
  | AssocTree.node t1 t2, ops =>
      let (ops1, ops2) := Vec.split
        (m := AssocTree.arity t1) (n := AssocTree.arity t2) ops
      AssocTree.node (BinaryTreeOp.graft t1 ops1) (BinaryTreeOp.graft t2 ops2)

theorem BinaryTreeOp.graft_node (t₁ t₂ : AssocTree)
    (ops : Vec BinaryTreeOp (AssocTree.node t₁ t₂).arity) :
    BinaryTreeOp.graft (AssocTree.node t₁ t₂) ops =
      AssocTree.node (BinaryTreeOp.graft t₁ (Vec.split (m := t₁.arity) (n := t₂.arity) ops).1)
        (BinaryTreeOp.graft t₂ (Vec.split (m := t₁.arity) (n := t₂.arity) ops).2) := rfl

private theorem sum_append' (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih, Nat.add_assoc]

theorem BinaryTreeOp.arity_graft :
    ∀ (t : BinaryTreeOp) (gs : Vec BinaryTreeOp (AssocTree.arity t)),
    AssocTree.arity (BinaryTreeOp.graft t gs) = (gs.toList.map AssocTree.arity).sum
  | AssocTree.leaf, Vec.cons _ Vec.nil => rfl
  | AssocTree.node t₁ t₂, gs => by
      rw [BinaryTreeOp.graft_node]
      show AssocTree.arity _ + AssocTree.arity _ = _
      rw [arity_graft t₁, arity_graft t₂, ← sum_append', ← List.map_append]
      exact _root_.congrArg (fun l => (List.map AssocTree.arity l).sum)
        (Vec.toList_split (m := t₁.arity) (n := t₂.arity) gs)

private theorem replicate_append (x : BinaryTreeOp) (m n : Nat) :
    (Vec.replicate x (m + n)).toList =
      (Vec.replicate x m).toList ++ (Vec.replicate x n).toList := by
  rw [Vec.toList_replicate, Vec.toList_replicate, Vec.toList_replicate,
    List.replicate_append_replicate]

theorem BinaryTreeOp.graft_unit_right : ∀ t : BinaryTreeOp,
    BinaryTreeOp.graft t (Vec.replicate BinaryTreeOp.unit (AssocTree.arity t)) = t
  | AssocTree.leaf => rfl
  | AssocTree.node t₁ t₂ => by
      rw [BinaryTreeOp.graft_node]
      have h := Vec.split_eq (m := t₁.arity) (n := t₂.arity)
        (xs := Vec.replicate BinaryTreeOp.unit (t₁.arity + t₂.arity))
        (replicate_append BinaryTreeOp.unit t₁.arity t₂.arity)
      show AssocTree.node (BinaryTreeOp.graft t₁ (Vec.split (m := t₁.arity) (n := t₂.arity)
          (Vec.replicate BinaryTreeOp.unit (t₁.arity + t₂.arity))).1)
        (BinaryTreeOp.graft t₂ (Vec.split (m := t₁.arity) (n := t₂.arity)
          (Vec.replicate BinaryTreeOp.unit (t₁.arity + t₂.arity))).2) = _
      rw [h, graft_unit_right t₁, graft_unit_right t₂]

/-- Splitting the entries of a flattened list of blocks along a tree with two branches. -/
private theorem split_blocks {X : Type v} {Y : Type u} {ar : Y → Nat} {m n : Nat}
    (B : Vec (Σ g : Y, Vec X (ar g)) (m + n)) {k l : Nat}
    (hk : k = ((B.split.1.toList.map fun b => ar b.1).sum))
    (hs : Vec X (k + l)) (h : hs.toList = B.toList.flatMap (fun b => b.2.toList)) :
    hs.split.1.toList = B.split.1.toList.flatMap (fun b => b.2.toList) ∧
      hs.split.2.toList = B.split.2.toList.flatMap (fun b => b.2.toList) := by
  have h1 : hs.split.1.toList ++ hs.split.2.toList =
      B.split.1.toList.flatMap (fun b => b.2.toList) ++
        B.split.2.toList.flatMap (fun b => b.2.toList) := by
    rw [Vec.toList_split, h, ← List.flatMap_append, Vec.toList_split]
  refine List.append_inj h1 ?_
  rw [Vec.length_toList, hk, List.length_flatMap]
  refine _root_.congrArg List.sum (List.map_congr_left fun b _ => ?_)
  exact (Vec.length_toList b.2).symm

theorem BinaryTreeOp.graft_assoc : ∀ (t : BinaryTreeOp)
    (B : Vec (Σ g : BinaryTreeOp, Vec BinaryTreeOp (AssocTree.arity g)) (AssocTree.arity t))
    (hs : Vec BinaryTreeOp (AssocTree.arity (BinaryTreeOp.graft t (B.map Sigma.fst)))),
    hs.toList = B.toList.flatMap (fun b => b.2.toList) →
      BinaryTreeOp.graft (BinaryTreeOp.graft t (B.map Sigma.fst)) hs =
        BinaryTreeOp.graft t (B.map fun b => BinaryTreeOp.graft b.1 b.2)
  | AssocTree.leaf, Vec.cons ⟨g, gs⟩ Vec.nil, hs, h => by
      have h' : hs = gs := Vec.ext_toList (h.trans (List.append_nil _))
      exact _root_.congrArg (BinaryTreeOp.graft g) h'
  | AssocTree.node t₁ t₂, B, hs, h => by
      have e1 : BinaryTreeOp.graft (AssocTree.node t₁ t₂) (B.map Sigma.fst) =
          AssocTree.node
            (BinaryTreeOp.graft t₁
              ((Vec.split (m := t₁.arity) (n := t₂.arity) B).1.map Sigma.fst))
            (BinaryTreeOp.graft t₂
              ((Vec.split (m := t₁.arity) (n := t₂.arity) B).2.map Sigma.fst)) := by
        rw [BinaryTreeOp.graft_node]
        exact _root_.congrArg
          (fun z => AssocTree.node (BinaryTreeOp.graft t₁ z.1) (BinaryTreeOp.graft t₂ z.2))
          (Vec.split_map (m := t₁.arity) (n := t₂.arity) Sigma.fst B)
      have e2 : BinaryTreeOp.graft (AssocTree.node t₁ t₂)
            (B.map fun b => BinaryTreeOp.graft b.1 b.2) =
          AssocTree.node
            (BinaryTreeOp.graft t₁ ((Vec.split (m := t₁.arity) (n := t₂.arity) B).1.map
              fun b => BinaryTreeOp.graft b.1 b.2))
            (BinaryTreeOp.graft t₂ ((Vec.split (m := t₁.arity) (n := t₂.arity) B).2.map
              fun b => BinaryTreeOp.graft b.1 b.2)) := by
        rw [BinaryTreeOp.graft_node]
        exact _root_.congrArg
          (fun z => AssocTree.node (BinaryTreeOp.graft t₁ z.1) (BinaryTreeOp.graft t₂ z.2))
          (Vec.split_map (m := t₁.arity) (n := t₂.arity) (fun b => BinaryTreeOp.graft b.1 b.2) B)
      revert hs h
      rw [e1, e2]
      intro hs h
      have key := split_blocks (ar := AssocTree.arity) (m := t₁.arity) (n := t₂.arity) B
        (k := AssocTree.arity (BinaryTreeOp.graft t₁
          ((Vec.split (m := t₁.arity) (n := t₂.arity) B).1.map Sigma.fst)))
        (l := AssocTree.arity (BinaryTreeOp.graft t₂
          ((Vec.split (m := t₁.arity) (n := t₂.arity) B).2.map Sigma.fst)))
        (by rw [BinaryTreeOp.arity_graft, Vec.toList_map, List.map_map]; rfl) hs h
      rw [BinaryTreeOp.graft_node, graft_assoc t₁ _ _ key.1, graft_assoc t₂ _ _ key.2]

/-- The operad of planar binary trees under grafting.  This is the free nonsymmetric
operad on one binary operation; its universal property is not proved here.  That operation
does not satisfy the associative law (`binaryTreeOperad_not_associative`); the associative
operad is `associativeOperad`. -/
noncomputable def binaryTreeOperad : Operad BinaryTreeOp where
  arity := AssocTree.arity
  unit := BinaryTreeOp.unit
  graft := BinaryTreeOp.graft
  arity_unit := rfl
  arity_graft := BinaryTreeOp.arity_graft
  graft_unit_left := fun gs g h => by
    match gs, h with
    | Vec.cons x Vec.nil, h => exact (List.cons.inj h).1
  graft_unit_right := BinaryTreeOp.graft_unit_right
  graft_assoc := BinaryTreeOp.graft_assoc

/-- The associative operad: one operation in each arity, so an operation is its arity.
Grafting adds up the arities. -/
def associativeOperad : Operad Nat where
  arity := id
  unit := 1
  graft := fun _ gs => gs.toList.sum
  arity_unit := rfl
  arity_graft := fun _ gs => by
    rw [List.map_id]
    rfl
  graft_unit_left := fun gs g h => by
    rw [h]
    exact Nat.add_zero g
  graft_unit_right := fun n => by
    show ((Vec.replicate 1 n).toList).sum = n
    rw [Vec.toList_replicate, List.sum_replicate_nat, Nat.mul_one]
  graft_assoc := fun f B hs h => by
    show hs.toList.sum = (B.map fun b => b.2.toList.sum).toList.sum
    rw [h, Vec.toList_map]
    induction B.toList with
    | nil => rfl
    | cons b l ih => rw [List.flatMap_cons, sum_append', ih, List.map_cons, List.sum_cons]

/-- Counting leaves respects grafting: it is a map of operads from binary trees to the
associative operad. -/
theorem arity_graft_eq (t : BinaryTreeOp) (gs : Vec BinaryTreeOp (AssocTree.arity t)) :
    AssocTree.arity (binaryTreeOperad.graft t gs) =
      associativeOperad.graft (AssocTree.arity t) (gs.map AssocTree.arity) := by
  show _ = (gs.map AssocTree.arity).toList.sum
  rw [Vec.toList_map]
  exact BinaryTreeOp.arity_graft t gs

/-- Left unit law for grafting of trees, on one tree. -/
theorem binaryTreeOperad_unit_left (op : BinaryTreeOp) :
    binaryTreeOperad.graft binaryTreeOperad.unit (Vec.singleton op) = op := by
  rfl

/-- The operadic unit has arity one. -/
theorem binaryTreeOperad_unit_arity :
    binaryTreeOperad.arity binaryTreeOperad.unit = 1 := by
  rfl

/-! ## Operad Action on Loop Spaces -/

/-- An algebra over a nonsymmetric operad: every operation acts on vectors of inputs, the
unit acts as the identity, and grafting acts as substitution. -/
structure OperadAction (Op : Type u) (O : Operad Op) (X : Type v) where
  /-- Evaluate an operation on a vector of inputs. -/
  act : (op : Op) → Vec X (O.arity op) → X
  /-- The unit returns its input. -/
  act_unit : ∀ (xs : Vec X (O.arity O.unit)) (x : X), xs.toList = [x] → act O.unit xs = x
  /-- A graft acts by evaluating the inner operations first.  `B` lists the inner operations
  with their inputs, and `xs` is the concatenation of those inputs. -/
  act_graft : ∀ (f : Op) (B : Vec (Σ g : Op, Vec X (O.arity g)) (O.arity f))
    (xs : Vec X (O.arity (O.graft f (B.map Sigma.fst)))),
    xs.toList = B.toList.flatMap (fun b => b.2.toList) →
      act (O.graft f (B.map Sigma.fst)) xs = act f (B.map fun b => act b.1 b.2)

/-- Evaluate a parenthesization tree on loop space inputs. -/
noncomputable def AssocTree.eval {A : Type u} {a : A} :
    (t : AssocTree) →
      Vec (LoopSpace A a) (AssocTree.arity t) → LoopSpace A a
  | AssocTree.leaf, Vec.cons p Vec.nil => p
  | AssocTree.node t1 t2, xs =>
      let (xs1, xs2) := Vec.split
        (m := AssocTree.arity t1) (n := AssocTree.arity t2) xs
      LoopSpace.comp (AssocTree.eval t1 xs1) (AssocTree.eval t2 xs2)

/-- Action of a tree operation on loop space. -/
noncomputable def BinaryTreeOp.act {A : Type u} {a : A} (op : BinaryTreeOp) :
    Vec (LoopSpace A a) (AssocTree.arity op) → LoopSpace A a :=
  AssocTree.eval op

theorem AssocTree.eval_node {A : Type u} {a : A} (t₁ t₂ : AssocTree)
    (xs : Vec (LoopSpace A a) (AssocTree.node t₁ t₂).arity) :
    AssocTree.eval (AssocTree.node t₁ t₂) xs =
      LoopSpace.comp (AssocTree.eval t₁ (Vec.split (m := t₁.arity) (n := t₂.arity) xs).1)
        (AssocTree.eval t₂ (Vec.split (m := t₁.arity) (n := t₂.arity) xs).2) := rfl

theorem AssocTree.eval_graft {A : Type u} {a : A} : ∀ (t : AssocTree)
    (B : Vec (Σ g : BinaryTreeOp, Vec (LoopSpace A a) (AssocTree.arity g)) (AssocTree.arity t))
    (xs : Vec (LoopSpace A a) (AssocTree.arity (BinaryTreeOp.graft t (B.map Sigma.fst)))),
    xs.toList = B.toList.flatMap (fun b => b.2.toList) →
      AssocTree.eval (BinaryTreeOp.graft t (B.map Sigma.fst)) xs =
        AssocTree.eval t (B.map fun b => AssocTree.eval b.1 b.2)
  | AssocTree.leaf, Vec.cons ⟨g, gs⟩ Vec.nil, xs, h => by
      have h' : xs = gs := Vec.ext_toList (h.trans (List.append_nil _))
      exact _root_.congrArg (AssocTree.eval g) h'
  | AssocTree.node t₁ t₂, B, xs, h => by
      have e1 : BinaryTreeOp.graft (AssocTree.node t₁ t₂) (B.map Sigma.fst) =
          AssocTree.node
            (BinaryTreeOp.graft t₁
              ((Vec.split (m := t₁.arity) (n := t₂.arity) B).1.map Sigma.fst))
            (BinaryTreeOp.graft t₂
              ((Vec.split (m := t₁.arity) (n := t₂.arity) B).2.map Sigma.fst)) := by
        rw [BinaryTreeOp.graft_node]
        exact _root_.congrArg
          (fun z => AssocTree.node (BinaryTreeOp.graft t₁ z.1) (BinaryTreeOp.graft t₂ z.2))
          (Vec.split_map (m := t₁.arity) (n := t₂.arity) Sigma.fst B)
      have e2 : AssocTree.eval (AssocTree.node t₁ t₂) (B.map fun b => AssocTree.eval b.1 b.2) =
          LoopSpace.comp
            (AssocTree.eval t₁ ((Vec.split (m := t₁.arity) (n := t₂.arity) B).1.map
              fun b => AssocTree.eval b.1 b.2))
            (AssocTree.eval t₂ ((Vec.split (m := t₁.arity) (n := t₂.arity) B).2.map
              fun b => AssocTree.eval b.1 b.2)) := by
        rw [AssocTree.eval_node]
        exact _root_.congrArg
          (fun z => LoopSpace.comp (AssocTree.eval t₁ z.1) (AssocTree.eval t₂ z.2))
          (Vec.split_map (m := t₁.arity) (n := t₂.arity)
            (fun b : Σ g : BinaryTreeOp, Vec (LoopSpace A a) (AssocTree.arity g) =>
              AssocTree.eval b.1 b.2) B)
      revert xs h
      rw [e1, e2]
      intro xs h
      have key := split_blocks (ar := AssocTree.arity) (m := t₁.arity) (n := t₂.arity) B
        (k := AssocTree.arity (BinaryTreeOp.graft t₁
          ((Vec.split (m := t₁.arity) (n := t₂.arity) B).1.map Sigma.fst)))
        (l := AssocTree.arity (BinaryTreeOp.graft t₂
          ((Vec.split (m := t₁.arity) (n := t₂.arity) B).2.map Sigma.fst)))
        (by rw [BinaryTreeOp.arity_graft, Vec.toList_map, List.map_map]; rfl) xs h
      rw [AssocTree.eval_node, eval_graft t₁ _ _ key.1, eval_graft t₂ _ _ key.2]

/-- The action of binary trees on loops: concatenate in the order that the tree prescribes. -/
noncomputable def loopOperadAction (A : Type u) (a : A) :
    OperadAction BinaryTreeOp binaryTreeOperad (LoopSpace A a) where
  act := fun op xs => BinaryTreeOp.act op xs
  act_unit := fun xs x h => by
    match xs, h with
    | Vec.cons y Vec.nil, h => exact (List.cons.inj h).1
  act_graft := AssocTree.eval_graft

/-- The concatenation of a list of loops. -/
noncomputable def concatLoops {A : Type u} {a : A} : List (LoopSpace A a) → LoopSpace A a
  | [] => LoopSpace.id
  | p :: ps => LoopSpace.comp p (concatLoops ps)

theorem concatLoops_append {A : Type u} {a : A} (ps qs : List (LoopSpace A a)) :
    concatLoops (ps ++ qs) = LoopSpace.comp (concatLoops ps) (concatLoops qs) := by
  induction ps with
  | nil => exact (Path.trans_refl_left (concatLoops qs)).symm
  | cons p ps ih =>
      exact (_root_.congrArg (LoopSpace.comp p) ih).trans
        (Path.trans_assoc p (concatLoops ps) (concatLoops qs)).symm

/-- The associative operad acts on loops by concatenation.  This uses that concatenation of
raw loops is strictly associative and unital. -/
noncomputable def loopAssociativeAction (A : Type u) (a : A) :
    OperadAction Nat associativeOperad (LoopSpace A a) where
  act := fun _ xs => concatLoops xs.toList
  act_unit := fun xs x h => by
    rw [h]
    exact Path.trans_refl_right x
  act_graft := fun f B xs h => by
    rw [h, Vec.toList_map]
    induction B.toList with
    | nil => rfl
    | cons b l ih =>
        rw [List.flatMap_cons, concatLoops_append, ih, List.map_cons]
        rfl

/-- The action of a tree on loops only depends on the number of its leaves: it is the action
of the associative operad. -/
theorem loop_action_factors {A : Type u} {a : A} : ∀ (t : AssocTree)
    (xs : Vec (LoopSpace A a) (AssocTree.arity t)),
    (loopOperadAction A a).act t xs = (loopAssociativeAction A a).act (AssocTree.arity t) xs
  | AssocTree.leaf, Vec.cons p Vec.nil => (Path.trans_refl_right p).symm
  | AssocTree.node t₁ t₂, xs => by
      show AssocTree.eval (AssocTree.node t₁ t₂) xs = concatLoops xs.toList
      have h₁ := loop_action_factors t₁ (Vec.split (m := t₁.arity) (n := t₂.arity) xs).1
      have h₂ := loop_action_factors t₂ (Vec.split (m := t₁.arity) (n := t₂.arity) xs).2
      have h₃ : concatLoops xs.toList =
          concatLoops ((Vec.split (m := t₁.arity) (n := t₂.arity) xs).1.toList ++
            (Vec.split (m := t₁.arity) (n := t₂.arity) xs).2.toList) :=
        _root_.congrArg concatLoops (Vec.toList_split (m := t₁.arity) (n := t₂.arity) xs).symm
      rw [AssocTree.eval_node, h₃, concatLoops_append]
      exact (_root_.congrArg (LoopSpace.comp · _) h₁).trans
        (_root_.congrArg (LoopSpace.comp _) h₂)

/-! ## Operad Laws from Path Composition -/

/-- Binary composition tree. -/
noncomputable def assocTreeBinary : BinaryTreeOp :=
  AssocTree.node AssocTree.leaf AssocTree.leaf

/-- Left-associated arity-3 tree. -/
noncomputable def assocTreeTripleLeft : BinaryTreeOp :=
  AssocTree.node (AssocTree.node AssocTree.leaf AssocTree.leaf) AssocTree.leaf

/-- Right-associated arity-3 tree. -/
noncomputable def assocTreeTripleRight : BinaryTreeOp :=
  AssocTree.node AssocTree.leaf (AssocTree.node AssocTree.leaf AssocTree.leaf)

/-- The two trees with three leaves are different operations of `binaryTreeOperad`. -/
theorem binaryTreeOperad_not_associative :
    binaryTreeOperad.arity assocTreeTripleLeft = binaryTreeOperad.arity assocTreeTripleRight ∧
      assocTreeTripleLeft ≠ assocTreeTripleRight :=
  ⟨rfl, fun h => by injection h with h _; exact AssocTree.noConfusion h⟩

/-- Two operations of the associative operad with the same arity are equal. -/
theorem associativeOperad_unique {m n : Nat}
    (h : associativeOperad.arity m = associativeOperad.arity n) : m = n := h

/-- Binary grafting is tree node formation. -/
theorem binaryTreeOperad_graft_binary (x y : BinaryTreeOp) :
    binaryTreeOperad.graft assocTreeBinary (Vec.of2 x y) = AssocTree.node x y := by
  rfl

/-- Left-associated ternary grafting. -/
theorem binaryTreeOperad_graft_triple_left (x y z : BinaryTreeOp) :
    binaryTreeOperad.graft assocTreeTripleLeft (Vec.of3 x y z) =
      AssocTree.node (AssocTree.node x y) z := by
  rfl

/-- Right-associated ternary grafting. -/
theorem binaryTreeOperad_graft_triple_right (x y z : BinaryTreeOp) :
    binaryTreeOperad.graft assocTreeTripleRight (Vec.of3 x y z) =
      AssocTree.node x (AssocTree.node y z) := by
  rfl

/-- Two nested binary grafts on the left are one graft into the left tree with three leaves. -/
theorem binaryTreeOperad_graft_nested_left (x y z : BinaryTreeOp) :
    binaryTreeOperad.graft assocTreeBinary
      (Vec.of2 (binaryTreeOperad.graft assocTreeBinary (Vec.of2 x y)) z) =
    binaryTreeOperad.graft assocTreeTripleLeft (Vec.of3 x y z) := by
  rfl

/-- Two nested binary grafts on the right are one graft into the right tree with three
leaves. -/
theorem binaryTreeOperad_graft_nested_right (x y z : BinaryTreeOp) :
    binaryTreeOperad.graft assocTreeBinary
      (Vec.of2 x (binaryTreeOperad.graft assocTreeBinary (Vec.of2 y z))) =
    binaryTreeOperad.graft assocTreeTripleRight (Vec.of3 x y z) := by
  rfl

/-- Unit operation acts as identity on loop inputs. -/
theorem binaryTreeOperad_action_unit {A : Type u} {a : A} (p : LoopSpace A a) :
    BinaryTreeOp.act binaryTreeOperad.unit (Vec.singleton p) = p := by
  rfl

/-- Associativity law for the loop operad action. -/
noncomputable def loop_action_associativity {A : Type u} {a : A}
    (p q r : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeTripleLeft (Vec.of3 p q r))
      (BinaryTreeOp.act assocTreeTripleRight (Vec.of3 p q r)) :=
  Homotopy.LoopSpaceAlgebra.comp_assoc_rweq (A := A) (a := a) p q r

/-- Left unit law for binary loop composition in the operad action. -/
noncomputable def loop_action_unit_left {A : Type u} {a : A}
    (p : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Vec.of2 (LoopSpace.id (A := A) (a := a)) p)) p :=
  Homotopy.LoopSpaceAlgebra.id_comp_rweq (A := A) (a := a) p

/-- Right unit law for binary loop composition in the operad action. -/
noncomputable def loop_action_unit_right {A : Type u} {a : A}
    (p : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Vec.of2 p (LoopSpace.id (A := A) (a := a)))) p :=
  Homotopy.LoopSpaceAlgebra.comp_id_rweq (A := A) (a := a) p

/-- Associativity for nested binary operad action on loops. -/
noncomputable def loop_action_associativity_binary {A : Type u} {a : A}
    (p q r : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Vec.of2 (BinaryTreeOp.act assocTreeBinary (Vec.of2 p q)) r))
      (BinaryTreeOp.act assocTreeBinary
        (Vec.of2 p (BinaryTreeOp.act assocTreeBinary (Vec.of2 q r)))) :=
  Homotopy.LoopSpaceAlgebra.comp_assoc_rweq (A := A) (a := a) p q r

/-- Left unit compatibility for binary operad action written via operad unit. -/
noncomputable def loop_action_unit_left_via_operad_unit {A : Type u} {a : A}
    (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Vec.of2 (BinaryTreeOp.act binaryTreeOperad.unit (Vec.singleton p)) q))
      (BinaryTreeOp.act assocTreeBinary (Vec.of2 p q)) := by
  exact rweq_of_eq rfl

/-- Right unit compatibility for binary operad action written via operad unit. -/
noncomputable def loop_action_unit_right_via_operad_unit {A : Type u} {a : A}
    (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Vec.of2 p (BinaryTreeOp.act binaryTreeOperad.unit (Vec.singleton q))))
      (BinaryTreeOp.act assocTreeBinary (Vec.of2 p q)) := by
  exact rweq_of_eq rfl

/-- The associativity and unit laws of loop concatenation, as rewrites.  The operad action
itself is `loopOperadAction`, and the one of the associative operad
`loopAssociativeAction`. -/
noncomputable def path_composition_defines_operad {A : Type u} {a : A} :
    (∀ p q r : LoopSpace A a,
      RwEq (LoopSpace.comp (LoopSpace.comp p q) r)
        (LoopSpace.comp p (LoopSpace.comp q r))) ×
    (∀ p : LoopSpace A a,
      RwEq (LoopSpace.comp (LoopSpace.id (A := A) (a := a)) p) p) ×
    (∀ p : LoopSpace A a,
      RwEq (LoopSpace.comp p (LoopSpace.id (A := A) (a := a))) p) := by
  refine ⟨?assoc, ?units⟩
  · intro p q r
    exact Homotopy.LoopSpaceAlgebra.comp_assoc_rweq (A := A) (a := a) p q r
  · refine ⟨?left, ?right⟩
    · intro p
      exact Homotopy.LoopSpaceAlgebra.id_comp_rweq (A := A) (a := a) p
    · intro p
      exact Homotopy.LoopSpaceAlgebra.comp_id_rweq (A := A) (a := a) p

/-- Associativity law extracted from `path_composition_defines_operad`. -/
noncomputable def path_composition_operad_assoc {A : Type u} {a : A}
    (p q r : LoopSpace A a) :
    RwEq (LoopSpace.comp (LoopSpace.comp p q) r)
      (LoopSpace.comp p (LoopSpace.comp q r)) :=
  (path_composition_defines_operad (A := A) (a := a)).1 p q r

/-- Left unit law extracted from `path_composition_defines_operad`. -/
noncomputable def path_composition_operad_unit_left {A : Type u} {a : A}
    (p : LoopSpace A a) :
    RwEq (LoopSpace.comp (LoopSpace.id (A := A) (a := a)) p) p :=
  (path_composition_defines_operad (A := A) (a := a)).2.1 p

/-- Right unit law extracted from `path_composition_defines_operad`. -/
noncomputable def path_composition_operad_unit_right {A : Type u} {a : A}
    (p : LoopSpace A a) :
    RwEq (LoopSpace.comp p (LoopSpace.id (A := A) (a := a))) p :=
  (path_composition_defines_operad (A := A) (a := a)).2.2 p

/-! ## Interchange with Symmetric Group Action -/

/-- The symmetric group on two letters. -/
inductive Symm2 where
  | id
  | swap
deriving DecidableEq

/-- Composition in the group `S₂`. -/
noncomputable def Symm2.comp : Symm2 → Symm2 → Symm2
  | Symm2.id, σ => σ
  | Symm2.swap, Symm2.id => Symm2.swap
  | Symm2.swap, Symm2.swap => Symm2.id

/-- Action of `S₂` on binary input vectors. -/
noncomputable def Symm2.actVec2 {α : Type u} : Symm2 → Vec α 2 → Vec α 2
  | Symm2.id, xs => xs
  | Symm2.swap, Vec.cons x (Vec.cons y Vec.nil) => Vec.of2 y x

/-- Identity of `S₂` acts trivially on binary vectors. -/
theorem symm2_act_id {α : Type u} (x y : α) :
    Symm2.actVec2 Symm2.id (Vec.of2 x y) = Vec.of2 x y := by
  rfl

/-- The swap permutation is an involution on binary vectors. -/
theorem symm2_swap_involutive {α : Type u} (x y : α) :
    Symm2.actVec2 Symm2.swap (Symm2.actVec2 Symm2.swap (Vec.of2 x y)) = Vec.of2 x y := by
  rfl

/-- The `S₂`-action on vectors is compatible with permutation composition. -/
theorem symm2_act_comp {α : Type u} (σ τ : Symm2) (x y : α) :
    Symm2.actVec2 (Symm2.comp σ τ) (Vec.of2 x y) =
      Symm2.actVec2 σ (Symm2.actVec2 τ (Vec.of2 x y)) := by
  cases σ <;> cases τ <;> rfl

/-- Left identity law for `S₂` composition. -/
theorem symm2_comp_id_left (σ : Symm2) :
    Symm2.comp Symm2.id σ = σ := by
  rfl

/-- Right identity law for `S₂` composition. -/
theorem symm2_comp_id_right (σ : Symm2) :
    Symm2.comp σ Symm2.id = σ := by
  cases σ <;> rfl

/-- Associativity law for `S₂` composition. -/
theorem symm2_comp_assoc (σ τ υ : Symm2) :
    Symm2.comp (Symm2.comp σ τ) υ = Symm2.comp σ (Symm2.comp τ υ) := by
  cases σ <;> cases τ <;> cases υ <;> rfl

/-- Interchange of binary operad action with composed symmetric action. -/
noncomputable def symm2_act_comp_interchange {A : Type u} {a : A}
    (σ τ : Symm2) (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Symm2.actVec2 (Symm2.comp σ τ) (Vec.of2 p q)))
      (BinaryTreeOp.act assocTreeBinary
        (Symm2.actVec2 σ (Symm2.actVec2 τ (Vec.of2 p q)))) := by
  cases σ <;> cases τ <;> exact rweq_of_eq rfl

/-- Interchange law between loop composition and the `S₂`-action on inputs. -/
noncomputable def loop_action_s2_interchange {A : Type u} {a : A}
    (σ : Symm2) (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary (Symm2.actVec2 σ (Vec.of2 p q)))
      (match σ with
       | Symm2.id => BinaryTreeOp.act assocTreeBinary (Vec.of2 p q)
       | Symm2.swap => BinaryTreeOp.act assocTreeBinary (Vec.of2 q p)) := by
  cases σ <;> exact rweq_of_eq rfl

/-- Identity permutation leaves binary operad action unchanged. -/
noncomputable def loop_action_s2_interchange_id {A : Type u} {a : A}
    (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary (Symm2.actVec2 Symm2.id (Vec.of2 p q)))
      (BinaryTreeOp.act assocTreeBinary (Vec.of2 p q)) := by
  exact rweq_of_eq rfl

/-- Swap permutation interchanges binary operad action inputs. -/
noncomputable def loop_action_s2_interchange_swap {A : Type u} {a : A}
    (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary (Symm2.actVec2 Symm2.swap (Vec.of2 p q)))
      (BinaryTreeOp.act assocTreeBinary (Vec.of2 q p)) := by
  exact rweq_of_eq rfl

/-- Interchange for composed `S₂` actions on binary operad inputs. -/
noncomputable def loop_action_s2_interchange_comp {A : Type u} {a : A}
    (σ τ : Symm2) (p q : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeBinary
      (Symm2.actVec2 (Symm2.comp σ τ) (Vec.of2 p q)))
      (BinaryTreeOp.act assocTreeBinary
        (Symm2.actVec2 σ (Symm2.actVec2 τ (Vec.of2 p q)))) :=
  symm2_act_comp_interchange (A := A) (a := a) σ τ p q

/-- Associativity of loop concatenation, as a rewrite. -/
noncomputable def loop_action_binary_distribute {A : Type u} {a : A}
    (p q r : LoopSpace A a) :
    RwEq (LoopSpace.comp (LoopSpace.comp p q) r)
      (LoopSpace.comp p (LoopSpace.comp q r)) := by
  exact Homotopy.LoopSpaceAlgebra.comp_assoc_rweq (A := A) (a := a) p q r

/-- The edge of the associahedron K₃: a rewrite between the actions of the two trees with
three leaves. -/
noncomputable def associahedron_k3 {A : Type u} {a : A}
    (p q r : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeTripleLeft (Vec.of3 p q r))
      (BinaryTreeOp.act assocTreeTripleRight (Vec.of3 p q r)) :=
  loop_action_associativity p q r

/-- Grafting unit leaves the binary tree unchanged. -/
theorem binaryTreeOperad_graft_unit_binary :
    binaryTreeOperad.graft assocTreeBinary
      (Vec.of2 BinaryTreeOp.unit BinaryTreeOp.unit) = assocTreeBinary := by
  rfl

/-- Operad action on singleton vector reduces to the identity map. -/
theorem loop_action_singleton {A : Type u} {a : A} (p : LoopSpace A a) :
    BinaryTreeOp.act AssocTree.leaf (Vec.singleton p) = p := by
  rfl

/-- Swap followed by swap on binary operad action returns to original. -/
theorem loop_action_swap_involutive {A : Type u} {a : A}
    (p q : LoopSpace A a) :
    BinaryTreeOp.act assocTreeBinary
      (Symm2.actVec2 Symm2.swap (Symm2.actVec2 Symm2.swap (Vec.of2 p q))) =
    BinaryTreeOp.act assocTreeBinary (Vec.of2 p q) := by
  rfl

/-- Binary tree has arity 2. -/
theorem assocTreeBinary_arity : AssocTree.arity assocTreeBinary = 2 := by
  rfl

/-- Left-associated triple tree has arity 3. -/
theorem assocTreeTripleLeft_arity : AssocTree.arity assocTreeTripleLeft = 3 := by
  rfl

/-- Right-associated triple tree has arity 3. -/
theorem assocTreeTripleRight_arity : AssocTree.arity assocTreeTripleRight = 3 := by
  rfl

/-! ## Associahedron Coherence -/

/-- Left-associated arity-4 operation. -/
noncomputable def assocTreeLeft : BinaryTreeOp :=
  AssocTree.node
    (AssocTree.node (AssocTree.node AssocTree.leaf AssocTree.leaf) AssocTree.leaf)
    AssocTree.leaf

/-- Right-associated arity-4 operation. -/
noncomputable def assocTreeRight : BinaryTreeOp :=
  AssocTree.node AssocTree.leaf
    (AssocTree.node AssocTree.leaf (AssocTree.node AssocTree.leaf AssocTree.leaf))

/-- A rewrite between the actions of the two outer trees with four leaves. -/
noncomputable def associahedron_k4_edge {A : Type u} {a : A}
    (p q r s : LoopSpace A a) :
    RwEq (BinaryTreeOp.act assocTreeLeft (Vec.of4 p q r s))
      (BinaryTreeOp.act assocTreeRight (Vec.of4 p q r s)) :=
  HigherCoherenceDerived.k4_route_short p q r s

/-- The associahedron K₄ for loops: the two routes around the pentagon, from the action of
`assocTreeLeft` to the action of `assocTreeRight`, are joined by a 3-cell. -/
noncomputable def associahedron_k4 {A : Type u} {a : A}
    (p q r s : LoopSpace A a) :
    OmegaGroupoid.RwEq₃
      (p := BinaryTreeOp.act assocTreeLeft (Vec.of4 p q r s))
      (q := BinaryTreeOp.act assocTreeRight (Vec.of4 p q r s))
      (HigherCoherenceDerived.k4_route_short p q r s)
      (HigherCoherenceDerived.k4_route_long p q r s) :=
  HigherCoherenceDerived.k4_pentagon_commutes p q r s

/-! ## Former names -/

@[deprecated binaryTreeOperad (since := "2026-12-23"), reducible]
alias assocOperad := binaryTreeOperad

@[deprecated BinaryTreeOp (since := "2026-12-23"), reducible]
alias AssocOp := BinaryTreeOp
@[deprecated BinaryTreeOp.act (since := "2026-12-23"), reducible]
alias AssocOp.act := BinaryTreeOp.act
@[deprecated BinaryTreeOp.arity_graft (since := "2026-12-23")]
alias AssocOp.arity_graft := BinaryTreeOp.arity_graft
@[deprecated BinaryTreeOp.graft (since := "2026-12-23"), reducible]
alias AssocOp.graft := BinaryTreeOp.graft
@[deprecated BinaryTreeOp.graft_assoc (since := "2026-12-23")]
alias AssocOp.graft_assoc := BinaryTreeOp.graft_assoc
@[deprecated BinaryTreeOp.graft_node (since := "2026-12-23")]
alias AssocOp.graft_node := BinaryTreeOp.graft_node
@[deprecated BinaryTreeOp.graft_unit_right (since := "2026-12-23")]
alias AssocOp.graft_unit_right := BinaryTreeOp.graft_unit_right
@[deprecated BinaryTreeOp.unit (since := "2026-12-23"), reducible]
alias AssocOp.unit := BinaryTreeOp.unit

@[deprecated binaryTreeOperad_not_associative (since := "2026-12-23")]
alias assocOperad_not_associative := binaryTreeOperad_not_associative

@[deprecated binaryTreeOperad_action_unit (since := "2026-12-23")]
alias assoc_operad_action_unit := binaryTreeOperad_action_unit

@[deprecated binaryTreeOperad_graft_nested_left (since := "2026-12-23")]
alias assoc_operad_associativity_left_explicit := binaryTreeOperad_graft_nested_left

@[deprecated binaryTreeOperad_graft_nested_right (since := "2026-12-23")]
alias assoc_operad_associativity_right_explicit := binaryTreeOperad_graft_nested_right

@[deprecated binaryTreeOperad_graft_binary (since := "2026-12-23")]
alias assoc_operad_graft_binary := binaryTreeOperad_graft_binary

@[deprecated binaryTreeOperad_graft_triple_left (since := "2026-12-23")]
alias assoc_operad_graft_triple_left := binaryTreeOperad_graft_triple_left

@[deprecated binaryTreeOperad_graft_triple_right (since := "2026-12-23")]
alias assoc_operad_graft_triple_right := binaryTreeOperad_graft_triple_right

@[deprecated binaryTreeOperad_graft_unit_binary (since := "2026-12-23")]
alias assoc_operad_graft_unit_binary := binaryTreeOperad_graft_unit_binary

@[deprecated binaryTreeOperad_unit_arity (since := "2026-12-23")]
alias assoc_operad_unit_arity := binaryTreeOperad_unit_arity

@[deprecated binaryTreeOperad_unit_left (since := "2026-12-23")]
alias assoc_operad_unit_left := binaryTreeOperad_unit_left

end OperadicStructure
end Path
end ComputationalPaths
