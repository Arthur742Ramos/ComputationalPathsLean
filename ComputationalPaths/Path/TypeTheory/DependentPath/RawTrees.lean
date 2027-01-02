/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax
import Mathlib.Logic.Encodable.Basic

/-!
# Dependent types over a presented groupoid: a list of all raw terms

If the vertices, edges, family symbols and points can be listed, so can the raw types and terms.
`Families.Listed` says this with `Encodable`: every generator has a number, and the generator can
be computed from its number.  An expression is written as a binary tree with numbers at the
leaves (`Exp.toTree`), and it can be read back (`Exp.ofTree_toTree`).  A tree is written as a list
of bits, and this list as a number (`RawTree.toNat`).

The result is the instance `Encodable (Exp S k)`.  It gives the test whether two raw expressions
are equal, which `TypeChecking.lean` needs, and it lets `FindNumeral.lean` search through all raw
terms.  Nothing here uses choice.
-/

-- Keep compiler-generated matches constructive under Lean 4.37.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

/-! ## Binary trees with numbers at the leaves -/

/-- Binary trees with numbers at the leaves. -/
inductive RawTree where
  | leaf (n : Nat)
  | node (a b : RawTree)

namespace RawTree

/-- Write a number in unary, in front of a list of bits. -/
def writeNat : Nat → List Bool → List Bool
  | 0, l => false :: l
  | n + 1, l => true :: writeNat n l

/-- Read a number in unary from a list of bits.  The rest of the list is returned too. -/
def readNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: l => some (0, l)
  | true :: l => (readNat l).map fun x => (x.1 + 1, x.2)

theorem readNat_writeNat (n : Nat) (l : List Bool) : readNat (writeNat n l) = some (n, l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writeNat, readNat, ih]; rfl

/-- Write a tree in front of a list of bits. -/
def write : RawTree → List Bool → List Bool
  | leaf n, l => false :: writeNat n l
  | node a b, l => true :: a.write (b.write l)

/-- Read a tree of depth less than `d` from a list of bits.  The rest of the list is returned
too. -/
def read : (d : Nat) → List Bool → Option (RawTree × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: l => (readNat l).map fun x => (leaf x.1, x.2)
  | d + 1, true :: l => (read d l).bind fun x => (read d x.2).map fun y => (node x.1 y.1, y.2)

/-- The number of nodes and leaves of a tree. -/
def size : RawTree → Nat
  | leaf _ => 1
  | node a b => a.size + b.size + 1

theorem read_write : ∀ (t : RawTree) {d : Nat} (l : List Bool), t.size ≤ d →
    read d (t.write l) = some (t, l)
  | leaf n, 0, _, h | node a b, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | leaf n, d + 1, l, _ => by rw [write, read, readNat_writeNat]; rfl
  | node a b, d + 1, l, h => by
      have h := Nat.le_of_succ_le_succ h
      rw [write, read, read_write a _ (Nat.le_trans (Nat.le_add_right _ _) h), Option.bind_some,
        read_write b _ (Nat.le_trans (Nat.le_add_left _ _) h)]
      rfl

theorem length_writeNat (n : Nat) (l : List Bool) : l.length ≤ (writeNat n l).length := by
  induction n with
  | zero => exact Nat.le_succ _
  | succ n ih => exact Nat.le_trans ih (Nat.le_succ _)

theorem size_le_length_write : ∀ (t : RawTree) (l : List Bool),
    t.size + l.length ≤ (t.write l).length
  | leaf n, l => by
      rw [size, Nat.add_comm]; exact Nat.succ_le_succ (length_writeNat n l)
  | node a b, l => by
      have ha := size_le_length_write a (b.write l)
      have hb := size_le_length_write b l
      have reassoc : a.size + b.size + 1 + l.length = a.size + (b.size + l.length) + 1 := by
        rw [Nat.add_right_comm (a.size + b.size) 1 l.length, Nat.add_assoc a.size b.size l.length]
      calc
        a.size + b.size + 1 + l.length = a.size + (b.size + l.length) + 1 := reassoc
        _ ≤ (a.write (b.write l)).length + 1 :=
          Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add_left hb _) ha)

/-- The number of a list of bits. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | false :: l => 2 * bitsToNat l + 1
  | true :: l => 2 * bitsToNat l + 2

private theorem half_le : ∀ n : Nat, n / 2 ≤ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      rw [Nat.div_eq_ite, if_pos ⟨Nat.two_pos, Nat.le_add_left 2 n⟩]
      change n / 2 + 1 ≤ n + 2
      exact Nat.succ_le_succ (Nat.le_trans (half_le n) (Nat.le_succ n))
termination_by structural n => n

private theorem half_even (n : Nat) : (2 * n) / 2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.mul_succ, Nat.div_eq_ite, if_pos ⟨Nat.two_pos, Nat.le_add_left 2 (2 * n)⟩,
        Nat.add_sub_cancel, ih]

private theorem half_odd (n : Nat) : (2 * n + 1) / 2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.mul_succ, Nat.add_right_comm (2 * n) 2 1, Nat.div_eq_ite,
        if_pos ⟨Nat.two_pos, Nat.le_add_left 2 (2 * n + 1)⟩, Nat.add_sub_cancel, ih]

/-- Decode using a step budget, decreasing the number by halving at each step. -/
private def bitsOfNatAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 => (n % 2 == 1) :: bitsOfNatAux fuel (n / 2)

private theorem bitsOfNatAux_eq (fuel fuel' n : Nat) (h : n ≤ fuel) (h' : n ≤ fuel') :
    bitsOfNatAux fuel n = bitsOfNatAux fuel' n := by
  induction fuel generalizing fuel' n with
  | zero => have := Nat.eq_zero_of_le_zero h; subst n; cases fuel' <;> rfl
  | succ fuel ih =>
    cases n with
    | zero => cases fuel' <;> rfl
    | succ n =>
      cases fuel' with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h')
      | succ fuel' =>
        simp only [bitsOfNatAux, List.cons.injEq, true_and]
        exact ih fuel' (n / 2)
          (Nat.le_trans (half_le n) (Nat.le_of_succ_le_succ h))
          (Nat.le_trans (half_le n) (Nat.le_of_succ_le_succ h'))

/-- The list of bits with a given number. -/
def bitsOfNat (n : Nat) : List Bool := bitsOfNatAux n n

@[simp] theorem bitsOfNat_zero : bitsOfNat 0 = [] := rfl

theorem bitsOfNat_succ (n : Nat) :
    bitsOfNat (n + 1) = (n % 2 == 1) :: bitsOfNat (n / 2) := by
  unfold bitsOfNat
  rw [bitsOfNatAux, bitsOfNatAux_eq n (n / 2) (n / 2) (half_le n) (Nat.le_refl _)]

theorem bitsOfNat_bitsToNat : ∀ l : List Bool, bitsOfNat (bitsToNat l) = l
  | [] => rfl
  | false :: l => by
      rw [bitsToNat, bitsOfNat_succ, Nat.mul_mod_right, half_even, bitsOfNat_bitsToNat l]
      rfl
  | true :: l => by
      rw [bitsToNat, show 2 * bitsToNat l + 2 = (2 * bitsToNat l + 1) + 1 from rfl,
        bitsOfNat_succ, Nat.mul_add_mod_self_left, half_odd, bitsOfNat_bitsToNat l]
      rfl

/-- The number of a tree. -/
def toNat (t : RawTree) : Nat := bitsToNat (t.write [])

/-- The tree with a given number, if there is one. -/
def ofNat (n : Nat) : Option RawTree :=
  let l := bitsOfNat n
  (read l.length l).map Prod.fst

theorem ofNat_toNat (t : RawTree) : ofNat t.toNat = some t := by
  simp only [ofNat, toNat, bitsOfNat_bitsToNat]
  rw [read_write t [] (size_le_length_write t [])]
  rfl

end RawTree

/-! ## Listed generators -/

variable {G : Graph.{u}}

/-- The generators can be listed: each vertex, edge, family symbol and point has a number, from
which it can be computed. -/
class Families.Listed (S : Families.{u} G) where
  /-- The numbers of the vertices. -/
  vertex : Encodable G.Vertex
  /-- The numbers of the edges between two vertices. -/
  edge : ∀ v w : G.Vertex, Encodable (G.Edge v w)
  /-- The numbers of the family symbols. -/
  sym : Encodable S.Sym
  /-- The numbers of the given points of a family over a vertex. -/
  pt : ∀ (F : S.Sym) (v : G.Vertex), Encodable (S.Pt F v)

attribute [instance_reducible, instance] Families.Listed.vertex Families.Listed.edge
  Families.Listed.sym Families.Listed.pt

open RawTree Encodable

/-! ## Base paths -/

section BasePaths

variable [Encodable G.Vertex] [∀ v w : G.Vertex, Encodable (G.Edge v w)]

/-- A base path as a tree. -/
def pathToTree : {v w : G.Vertex} → BasePath G v w → RawTree
  | v, w, .edge e =>
      node (leaf 0) (node (leaf (encode v)) (node (leaf (encode w)) (leaf (encode e))))
  | _, _, .refl v => node (leaf 1) (leaf (encode v))
  | _, _, .symm p => node (leaf 2) (pathToTree p)
  | _, _, .trans p q => node (leaf 3) (node (pathToTree p) (pathToTree q))

/-- The composite of two base paths, if the first ends where the second starts. -/
def composePaths :
    (p q : Σ v w : G.Vertex, BasePath G v w) → Option (Σ v w : G.Vertex, BasePath G v w)
  | ⟨v, w, p⟩, ⟨w', x, q⟩ =>
      letI := decidableEqOfEncodable G.Vertex
      if h : w' = w then some ⟨v, x, .trans p (h ▸ q)⟩ else none

/-- The base path of a tree, with its ends. -/
def pathOfTree : RawTree → Option (Σ v w : G.Vertex, BasePath G v w)
  | node (leaf 0) (node (leaf v) (node (leaf w) (leaf e))) =>
      (decode v).bind fun v => (decode w).bind fun w => (decode e).map fun e => ⟨v, w, .edge e⟩
  | node (leaf 1) (leaf v) => (decode v).map fun v => ⟨v, v, .refl v⟩
  | node (leaf 2) p => (pathOfTree p).map fun p => ⟨p.2.1, p.1, .symm p.2.2⟩
  | node (leaf 3) (node p q) => (pathOfTree p).bind fun p => (pathOfTree q).bind fun q =>
      composePaths p q
  | _ => none
theorem pathOfTree_pathToTree : ∀ {v w : G.Vertex} (p : BasePath G v w),
    pathOfTree (pathToTree p) = some ⟨v, w, p⟩
  | v, w, .edge e => by
      simp only [pathToTree, pathOfTree, encodek, Option.bind_some, Option.map_some]
  | v, _, .refl _ => by simp only [pathToTree, pathOfTree, encodek, Option.map_some]
  | _, _, .symm p => by simp only [pathToTree, pathOfTree, pathOfTree_pathToTree p, Option.map_some]
  | _, _, .trans p q => by
      simp only [pathToTree, pathOfTree, pathOfTree_pathToTree p, pathOfTree_pathToTree q,
        Option.bind_some, composePaths, dif_pos]

end BasePaths

/-! ## Expressions -/

namespace Exp

variable {S : Families.{u} G} [S.Listed]

/-- An expression as a tree. -/
def toTree : {k : Kind} → Exp S k → RawTree
  | _, base => node (leaf 0) (leaf 0)
  | _, univ => node (leaf 1) (leaf 0)
  | _, nat => node (leaf 2) (leaf 0)
  | _, sig A B => node (leaf 3) (node A.toTree B.toTree)
  | _, pi A B => node (leaf 4) (node A.toTree B.toTree)
  | _, id A a b => node (leaf 5) (node A.toTree (node a.toTree b.toTree))
  | _, el a => node (leaf 6) a.toTree
  | _, refl a => node (leaf 7) a.toTree
  | _, pair B a b => node (leaf 8) (node B.toTree (node a.toTree b.toTree))
  | _, fst s => node (leaf 9) s.toTree
  | _, snd s => node (leaf 10) s.toTree
  | _, J C a d b p =>
      node (leaf 11) (node C.toTree (node a.toTree (node d.toTree (node b.toTree p.toTree))))
  | _, fstBeta B a b => node (leaf 12) (node B.toTree (node a.toTree b.toTree))
  | _, sndBeta B a b => node (leaf 13) (node B.toTree (node a.toTree b.toTree))
  | _, pairEta A B s => node (leaf 14) (node A.toTree (node B.toTree s.toTree))
  | _, jBeta C a d => node (leaf 15) (node C.toTree (node a.toTree d.toTree))
  | _, fnExtRefl A B f => node (leaf 16) (node A.toTree (node B.toTree f.toTree))
  | _, triangle A X B h s =>
      node (leaf 17) (node A.toTree (node X.toTree (node B.toTree (node h.toTree s.toTree))))
  | _, lam A B b => node (leaf 18) (node A.toTree (node B.toTree b.toTree))
  | _, app f a => node (leaf 19) (node f.toTree a.toTree)
  | _, lamBeta b a => node (leaf 20) (node b.toTree a.toTree)
  | _, fnExt A B f g h =>
      node (leaf 21) (node A.toTree (node B.toTree (node f.toTree (node g.toTree h.toTree))))
  | _, fnExtBeta A B f g h a =>
      node (leaf 22) (node A.toTree (node B.toTree (node f.toTree (node g.toTree
        (node h.toTree a.toTree)))))
  | _, fnExtEta A B f g p =>
      node (leaf 23) (node A.toTree (node B.toTree (node f.toTree (node g.toTree p.toTree))))
  | _, fnExtTriangle A B f g p a =>
      node (leaf 24) (node A.toTree (node B.toTree (node f.toTree (node g.toTree
        (node p.toTree a.toTree)))))
  | _, fnExtReflTriangle A B f a =>
      node (leaf 25) (node A.toTree (node B.toTree (node f.toTree a.toTree)))
  | _, code A => node (leaf 26) A.toTree
  | _, pack A a => node (leaf 27) (node A.toTree a.toTree)
  | _, unpack A x => node (leaf 28) (node A.toTree x.toTree)
  | _, unpackPack A a => node (leaf 29) (node A.toTree a.toTree)
  | _, packUnpack A x => node (leaf 30) (node A.toTree x.toTree)
  | _, codeTriangle A x => node (leaf 31) (node A.toTree x.toTree)
  | _, ua a b f g h k =>
      node (leaf 32) (node a.toTree (node b.toTree (node f.toTree (node g.toTree
        (node h.toTree k.toTree)))))
  | _, uaBeta a b f g h k x =>
      node (leaf 33) (node a.toTree (node b.toTree (node f.toTree (node g.toTree
        (node h.toTree (node k.toTree x.toTree))))))
  | _, isSet p q => node (leaf 34) (node p.toTree q.toTree)
  | _, zero => node (leaf 35) (leaf 0)
  | _, succ n => node (leaf 36) n.toTree
  | _, natRec C z s n => node (leaf 37) (node C.toTree (node z.toTree (node s.toTree n.toTree)))
  | _, zeroBeta C z s => node (leaf 38) (node C.toTree (node z.toTree s.toTree))
  | _, succBeta C z s n => node (leaf 39) (node C.toTree (node z.toTree (node s.toTree n.toTree)))
  | _, split A B C c s =>
      node (leaf 40) (node A.toTree (node B.toTree (node C.toTree (node c.toTree s.toTree))))
  | _, splitBeta A B C c a b =>
      node (leaf 41) (node A.toTree (node B.toTree (node C.toTree (node c.toTree
        (node a.toTree b.toTree)))))
  | _, fam F a => node (leaf 42) (node (leaf (encode F)) a.toTree)
  | _, var i => node (leaf 43) (leaf i)
  | _, vertex v => node (leaf 44) (leaf (encode v))
  | _, point (F := F) (v := v) x =>
      node (leaf 45) (node (leaf (encode F)) (node (leaf (encode v)) (leaf (encode x))))
  | _, edge (v := v) (w := w) e =>
      node (leaf 46) (node (leaf (encode v)) (node (leaf (encode w)) (leaf (encode e))))
  | _, rel p q => node (leaf 47) (node (pathToTree p) (pathToTree q))
  | _, over (F := F) (v := v) (w := w) e x y =>
      node (leaf 48) (node (leaf (encode F)) (node (leaf (encode v)) (node (leaf (encode w))
        (node (leaf (encode e)) (node (leaf (encode x)) (leaf (encode y)))))))

/-- The term for a relation between two base paths, if they have the same ends. -/
def relOfPaths : (p q : Σ v w : G.Vertex, BasePath G v w) → Option (Tm S)
  | ⟨v, w, p⟩, ⟨v', w', q⟩ =>
      letI := decidableEqOfEncodable G.Vertex
      if h : v' = v then if h' : w' = w then some (.rel p (h ▸ h' ▸ q)) else none else none

/-- The expression of a tree. -/
def ofTree : (k : Kind) → RawTree → Option (Exp S k)
  | .ty, node (leaf 0) _ => some .base
  | .ty, node (leaf 1) _ => some .univ
  | .ty, node (leaf 2) _ => some .nat
  | .ty, node (leaf 3) (node A B) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).map fun B => .sig A B
  | .ty, node (leaf 4) (node A B) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).map fun B => .pi A B
  | .ty, node (leaf 5) (node A (node a b)) =>
      (ofTree .ty A).bind fun A => (ofTree .tm a).bind fun a =>
      (ofTree .tm b).map fun b => .id A a b
  | .ty, node (leaf 6) a =>
      (ofTree .tm a).map fun a => .el a
  | .tm, node (leaf 7) a =>
      (ofTree .tm a).map fun a => .refl a
  | .tm, node (leaf 8) (node B (node a b)) =>
      (ofTree .ty B).bind fun B => (ofTree .tm a).bind fun a =>
      (ofTree .tm b).map fun b => .pair B a b
  | .tm, node (leaf 9) s =>
      (ofTree .tm s).map fun s => .fst s
  | .tm, node (leaf 10) s =>
      (ofTree .tm s).map fun s => .snd s
  | .tm, node (leaf 11) (node C (node a (node d (node b p)))) =>
      (ofTree .ty C).bind fun C => (ofTree .tm a).bind fun a => (ofTree .tm d).bind fun d =>
      (ofTree .tm b).bind fun b => (ofTree .tm p).map fun p => .J C a d b p
  | .tm, node (leaf 12) (node B (node a b)) =>
      (ofTree .ty B).bind fun B => (ofTree .tm a).bind fun a =>
      (ofTree .tm b).map fun b => .fstBeta B a b
  | .tm, node (leaf 13) (node B (node a b)) =>
      (ofTree .ty B).bind fun B => (ofTree .tm a).bind fun a =>
      (ofTree .tm b).map fun b => .sndBeta B a b
  | .tm, node (leaf 14) (node A (node B s)) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B =>
      (ofTree .tm s).map fun s => .pairEta A B s
  | .tm, node (leaf 15) (node C (node a d)) =>
      (ofTree .ty C).bind fun C => (ofTree .tm a).bind fun a =>
      (ofTree .tm d).map fun d => .jBeta C a d
  | .tm, node (leaf 16) (node A (node B f)) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B =>
      (ofTree .tm f).map fun f => .fnExtRefl A B f
  | .tm, node (leaf 17) (node A (node X (node B (node h s)))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty X).bind fun X => (ofTree .ty B).bind fun B =>
      (ofTree .tm h).bind fun h => (ofTree .tm s).map fun s => .triangle A X B h s
  | .tm, node (leaf 18) (node A (node B b)) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B =>
      (ofTree .tm b).map fun b => .lam A B b
  | .tm, node (leaf 19) (node f a) =>
      (ofTree .tm f).bind fun f => (ofTree .tm a).map fun a => .app f a
  | .tm, node (leaf 20) (node b a) =>
      (ofTree .tm b).bind fun b => (ofTree .tm a).map fun a => .lamBeta b a
  | .tm, node (leaf 21) (node A (node B (node f (node g h)))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .tm f).bind fun f =>
      (ofTree .tm g).bind fun g => (ofTree .tm h).map fun h => .fnExt A B f g h
  | .tm, node (leaf 22) (node A (node B (node f (node g (node h a))))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .tm f).bind fun f =>
      (ofTree .tm g).bind fun g => (ofTree .tm h).bind fun h =>
      (ofTree .tm a).map fun a => .fnExtBeta A B f g h a
  | .tm, node (leaf 23) (node A (node B (node f (node g p)))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .tm f).bind fun f =>
      (ofTree .tm g).bind fun g => (ofTree .tm p).map fun p => .fnExtEta A B f g p
  | .tm, node (leaf 24) (node A (node B (node f (node g (node p a))))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .tm f).bind fun f =>
      (ofTree .tm g).bind fun g => (ofTree .tm p).bind fun p =>
      (ofTree .tm a).map fun a => .fnExtTriangle A B f g p a
  | .tm, node (leaf 25) (node A (node B (node f a))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .tm f).bind fun f =>
      (ofTree .tm a).map fun a => .fnExtReflTriangle A B f a
  | .tm, node (leaf 26) A =>
      (ofTree .ty A).map fun A => .code A
  | .tm, node (leaf 27) (node A a) =>
      (ofTree .ty A).bind fun A => (ofTree .tm a).map fun a => .pack A a
  | .tm, node (leaf 28) (node A x) =>
      (ofTree .ty A).bind fun A => (ofTree .tm x).map fun x => .unpack A x
  | .tm, node (leaf 29) (node A a) =>
      (ofTree .ty A).bind fun A => (ofTree .tm a).map fun a => .unpackPack A a
  | .tm, node (leaf 30) (node A x) =>
      (ofTree .ty A).bind fun A => (ofTree .tm x).map fun x => .packUnpack A x
  | .tm, node (leaf 31) (node A x) =>
      (ofTree .ty A).bind fun A => (ofTree .tm x).map fun x => .codeTriangle A x
  | .tm, node (leaf 32) (node a (node b (node f (node g (node h k))))) =>
      (ofTree .tm a).bind fun a => (ofTree .tm b).bind fun b => (ofTree .tm f).bind fun f =>
      (ofTree .tm g).bind fun g => (ofTree .tm h).bind fun h =>
      (ofTree .tm k).map fun k => .ua a b f g h k
  | .tm, node (leaf 33) (node a (node b (node f (node g (node h (node k x)))))) =>
      (ofTree .tm a).bind fun a => (ofTree .tm b).bind fun b => (ofTree .tm f).bind fun f =>
      (ofTree .tm g).bind fun g => (ofTree .tm h).bind fun h => (ofTree .tm k).bind fun k =>
      (ofTree .tm x).map fun x => .uaBeta a b f g h k x
  | .tm, node (leaf 34) (node p q) =>
      (ofTree .tm p).bind fun p => (ofTree .tm q).map fun q => .isSet p q
  | .tm, node (leaf 35) _ => some .zero
  | .tm, node (leaf 36) n =>
      (ofTree .tm n).map fun n => .succ n
  | .tm, node (leaf 37) (node C (node z (node s n))) =>
      (ofTree .ty C).bind fun C => (ofTree .tm z).bind fun z => (ofTree .tm s).bind fun s =>
      (ofTree .tm n).map fun n => .natRec C z s n
  | .tm, node (leaf 38) (node C (node z s)) =>
      (ofTree .ty C).bind fun C => (ofTree .tm z).bind fun z =>
      (ofTree .tm s).map fun s => .zeroBeta C z s
  | .tm, node (leaf 39) (node C (node z (node s n))) =>
      (ofTree .ty C).bind fun C => (ofTree .tm z).bind fun z => (ofTree .tm s).bind fun s =>
      (ofTree .tm n).map fun n => .succBeta C z s n
  | .tm, node (leaf 40) (node A (node B (node C (node c s)))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .ty C).bind fun C =>
      (ofTree .tm c).bind fun c => (ofTree .tm s).map fun s => .split A B C c s
  | .tm, node (leaf 41) (node A (node B (node C (node c (node a b))))) =>
      (ofTree .ty A).bind fun A => (ofTree .ty B).bind fun B => (ofTree .ty C).bind fun C =>
      (ofTree .tm c).bind fun c => (ofTree .tm a).bind fun a =>
      (ofTree .tm b).map fun b => .splitBeta A B C c a b
  | .ty, node (leaf 42) (node (leaf F) a) =>
      (decode F).bind fun F => (ofTree .tm a).map fun a => .fam F a
  | .tm, node (leaf 43) (leaf i) => some (.var i)
  | .tm, node (leaf 44) (leaf v) => (decode v).map .vertex
  | .tm, node (leaf 45) (node (leaf F) (node (leaf v) (leaf x))) =>
      (decode F).bind fun F => (decode v).bind fun v => (decode x).map fun x =>
        .point (F := F) (v := v) x
  | .tm, node (leaf 46) (node (leaf v) (node (leaf w) (leaf e))) =>
      (decode v).bind fun v => (decode w).bind fun w => (decode e).map fun e =>
        .edge (v := v) (w := w) e
  | .tm, node (leaf 47) (node p q) =>
      (pathOfTree p).bind fun p => (pathOfTree q).bind fun q =>
        relOfPaths p q
  | .tm, node (leaf 48) (node (leaf F) (node (leaf v) (node (leaf w) (node (leaf e)
      (node (leaf x) (leaf y)))))) =>
      (decode F).bind fun F => (decode v).bind fun v => (decode w).bind fun w =>
        (decode e).bind fun e => (decode x).bind fun x => (decode y).map fun y =>
          .over (F := F) (v := v) (w := w) e x y
  | _, _ => none

theorem ofTree_toTree {k : Kind} (t : Exp S k) : ofTree k t.toTree = some t := by
  induction t <;> first
    | rfl
    | change Option.map _ _ = _
      simp only [encodek, Option.map_some, *]
    | change Option.bind _ _ = _
      simp only [encodek, Option.bind_some, Option.map_some, pathOfTree_pathToTree, relOfPaths,
        dif_pos, *]

end Exp

/-- All raw types and all raw terms can be listed. -/
instance {S : Families.{u} G} [S.Listed] (k : Kind) : Encodable (Exp S k) :=
  Encodable.ofLeftInjection (fun t => t.toTree.toNat)
    (fun n => (RawTree.ofNat n).bind (Exp.ofTree k))
    fun t => by rw [RawTree.ofNat_toNat]; exact Exp.ofTree_toTree t

/-- Equality of raw expressions is decidable. -/
instance {S : Families.{u} G} [S.Listed] (k : Kind) : DecidableEq (Exp S k) :=
  Encodable.decidableEqOfEncodable _

end ComputationalPaths.DependentPath
