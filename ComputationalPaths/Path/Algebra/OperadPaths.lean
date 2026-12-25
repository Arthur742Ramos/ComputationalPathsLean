/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Algebra.OperadTheory

/-!
# Operads

This module defines colored operads, nonsymmetric operads with composition `γ`, the
endomorphism operad of a type, ideals and modules of an operad, and the vertices and edges of
the associahedra.

## Key Results

- `ColoredOperad`: nonsymmetric colored operads with partial composition and all laws
- `monoidColoredOperad_iff`: a monoid gives one exactly when it is commutative
- `NSOperad`: nonsymmetric operads with composition `γ`, unit and associativity
- `EndomorphismOperad`: the endomorphism operad End(X)
- `Associahedron`: all bracketings of `n` factors and all single reassociations; `K3` is an
  interval
- `StasheffTree.internalEdges_eq`: a binary tree with `n ≥ 2` leaves has `n - 2` internal
  edges
- `OperadIdeal`, `OperadModule`: closed under, and compatible with, composition

Faces of the associahedra of dimension two and more, quotients by ideals and the bar
construction are not defined here.

## References

- Loday & Vallette, "Algebraic Operads"
- Stasheff, "Homotopy Associativity of H-Spaces"
- Markl, Shnider & Stasheff, "Operads in Algebra, Topology, and Physics"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace OperadPaths

open OperadTheory

universe u v

/-! ## Colored operads -/

/-- A nonsymmetric colored operad, also called a multicategory (Leinster, Section 2.1), with
partial composition.  `comp l r hA hR f g` puts `g` into the input of `f` that has the colors
`l` before it and `r` after it.  The color lists `A` and `R` of `f` and of the result are
separate arguments with equations, so that no operation has to be moved along an equation of
lists.  The laws are the two unit laws, and associativity for nested and for parallel
composition. -/
structure ColoredOperad (C : Type u) where
  /-- Operations with given input and output colors. -/
  ops : (inputs : List C) → (output : C) → Type v
  /-- The identity operation at each color. -/
  idOp : (c : C) → ops [c] c
  /-- Partial composition of operations. -/
  comp : {A inputs R : List C} → {mid output : C} → (l r : List C) →
    A = l ++ mid :: r → R = l ++ inputs ++ r →
    ops A output → ops inputs mid → ops R output
  /-- Left unit law. -/
  comp_id_left : {inputs : List C} → {output : C} →
    (f : ops inputs output) → (h : inputs = [] ++ inputs ++ []) →
    comp [] [] rfl h (idOp output) f = f
  /-- Right unit law, at every input. -/
  comp_id_right : {A : List C} → {c output : C} → (l r : List C) →
    (h : A = l ++ c :: r) → (h' : A = l ++ [c] ++ r) → (f : ops A output) →
    comp l r h h' f (idOp c) = f
  /-- Nested composition: `h` goes into an input of `g`, and `g` into an input of `f`. -/
  comp_nested : {A B D R S T : List C} → {m m' output : C} → (l r l' r' : List C) →
    (f : ops A output) → (g : ops B m) → (h : ops D m') →
    (e₁ : A = l ++ m :: r) → (e₂ : R = l ++ B ++ r) →
    (e₃ : R = (l ++ l') ++ m' :: (r' ++ r)) → (e₄ : T = (l ++ l') ++ D ++ (r' ++ r)) →
    (e₅ : B = l' ++ m' :: r') → (e₆ : S = l' ++ D ++ r') → (e₇ : T = l ++ S ++ r) →
    comp (l ++ l') (r' ++ r) e₃ e₄ (comp l r e₁ e₂ f g) h =
      comp l r e₁ e₇ f (comp l' r' e₅ e₆ g h)
  /-- Parallel composition: `g` and `h` go into two different inputs of `f`. -/
  comp_parallel : {A B D R S T : List C} → {m m' output : C} → (l s r : List C) →
    (f : ops A output) → (g : ops B m) → (h : ops D m') →
    (e₁ : A = l ++ m :: (s ++ m' :: r)) → (e₂ : R = l ++ B ++ (s ++ m' :: r)) →
    (e₃ : R = (l ++ B ++ s) ++ m' :: r) → (e₄ : T = (l ++ B ++ s) ++ D ++ r) →
    (e₅ : A = (l ++ m :: s) ++ m' :: r) → (e₆ : S = (l ++ m :: s) ++ D ++ r) →
    (e₇ : S = l ++ m :: (s ++ D ++ r)) → (e₈ : T = l ++ B ++ (s ++ D ++ r)) →
    comp (l ++ B ++ s) r e₃ e₄ (comp l (s ++ m' :: r) e₁ e₂ f g) h =
      comp l (s ++ D ++ r) e₇ e₈ (comp (l ++ m :: s) r e₅ e₆ f h) g

/-- Path-valued left unit law for colored operads. -/
noncomputable def ColoredOperad.comp_id_left_path {C : Type u} (O : ColoredOperad C)
    {inputs : List C} {output : C} (f : O.ops inputs output) :
    Path (O.comp [] [] rfl (List.append_nil inputs).symm (O.idOp output) f) f :=
  Path.stepChain (O.comp_id_left f (List.append_nil inputs).symm)

/-- Path-valued right unit law for an operation with one input. -/
noncomputable def ColoredOperad.comp_id_right_path {C : Type u} (O : ColoredOperad C)
    {c : C} {output : C} (f : O.ops [c] output) :
    Path (O.comp [] [] rfl rfl f (O.idOp c)) f :=
  Path.stepChain (O.comp_id_right [] [] rfl rfl f)

/-- The elements of a commutative monoid as the operations of a colored operad with one color,
in every arity, with multiplication as partial composition. -/
def monoidColoredOperad (M : Type v) (mul : M → M → M) (one : M)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x)
    (comm : ∀ x y, mul x y = mul y x) : ColoredOperad.{0, v} Unit where
  ops := fun _ _ => M
  idOp := fun _ => one
  comp := fun _ _ _ _ f g => mul f g
  comp_id_left := fun f _ => one_mul f
  comp_id_right := fun _ _ _ _ f => mul_one f
  comp_nested := fun _ _ _ _ f g h _ _ _ _ _ _ _ => assoc f g h
  comp_parallel := fun _ _ _ f g h _ _ _ _ _ _ _ _ => by
    rw [assoc, assoc, comm g h]

/-- For a monoid, the law for parallel composition says that it is commutative. -/
theorem monoidColoredOperad_iff {M : Type v} {mul : M → M → M} {one : M}
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (one_mul : ∀ x, mul one x = x) :
    (∀ f g h : M, mul (mul f g) h = mul (mul f h) g) ↔ ∀ x y : M, mul x y = mul y x := by
  constructor
  · intro H x y
    have := H one x y
    rwa [one_mul, one_mul] at this
  · intro comm f g h
    rw [assoc, assoc, comm g h]

/-! ## Non-symmetric operads -/

/-- A nonsymmetric operad with composition `γ`: `gamma f gs` puts the operation `gs i` into
the input `i` of `f`.  Its arity is the sum of the arities, the unit is neutral on both sides,
and composition is associative.  In `gamma_assoc`, `H i` are the operations that go into the
inputs of `gs i`, and `hs` lists all of them in order. -/
structure NSOperad where
  /-- Operations of arity n. -/
  ops : Nat → Type u
  /-- The unit operation. -/
  unit : ops 1
  /-- Operadic composition γ: compose an n-ary operation with n operations. -/
  gamma : {n : Nat} → ops n → (Fin n → Σ k, ops k) → Σ m, ops m
  /-- Unit on the left. -/
  gamma_unit_left : {k : Nat} → (f : ops k) →
    gamma unit (fun _ => ⟨k, f⟩) = ⟨k, f⟩
  /-- Unit on the right. -/
  gamma_unit_right : {n : Nat} → (f : ops n) →
    gamma f (fun _ => ⟨1, unit⟩) = ⟨n, f⟩
  /-- The arity of a composite is the sum of the arities. -/
  gamma_arity : {n : Nat} → (f : ops n) → (gs : Fin n → Σ k, ops k) →
    (gamma f gs).1 = (List.ofFn fun i => (gs i).1).sum
  /-- Associativity. -/
  gamma_assoc : {n : Nat} → (f : ops n) → (gs : Fin n → Σ k, ops k) →
    (H : ∀ i, Fin (gs i).1 → Σ k, ops k) → (hs : Fin (gamma f gs).1 → Σ k, ops k) →
    List.ofFn hs = (List.ofFn fun i => List.ofFn (H i)).flatten →
      gamma (gamma f gs).2 hs = gamma f (fun i => gamma (gs i).2 (H i))

/-- Path-valued unit laws for non-symmetric operads. -/
noncomputable def NSOperad.gamma_unit_left_path (O : NSOperad) {k : Nat} (f : O.ops k) :
    Path (O.gamma O.unit (fun _ => ⟨k, f⟩)) ⟨k, f⟩ :=
  Path.stepChain (O.gamma_unit_left f)

/-- The unit is a right unit for the composition of the operad. -/
noncomputable def NSOperad.gamma_unit_right_path (O : NSOperad) {n : Nat} (f : O.ops n) :
    Path (O.gamma f (fun _ => ⟨1, O.unit⟩)) ⟨n, f⟩ :=
  Path.stepChain (O.gamma_unit_right f)

private theorem sum_flatten_map (l : List (List Nat)) :
    l.flatten.sum = (l.map List.sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
    induction a with
    | nil => exact (Nat.zero_add _).symm
    | cons x a ih' => rw [List.cons_append, List.sum_cons, List.sum_cons, ih', Nat.add_assoc]

private theorem sum_ofFn_one (n : Nat) : (List.ofFn fun _ : Fin n => 1).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, ih, Nat.add_comm]

/-- The associative operad: one operation in each arity. -/
def associativeNSOperad : NSOperad.{0} where
  ops := fun _ => Unit
  unit := ()
  gamma := fun _ gs => ⟨(List.ofFn fun i => (gs i).1).sum, ()⟩
  gamma_unit_left := fun {k} _ => by
    show (⟨(List.ofFn fun _ : Fin 1 => k).sum, ()⟩ : Σ _ : Nat, Unit) = ⟨k, ()⟩
    rw [show (List.ofFn fun _ : Fin 1 => k).sum = k from Nat.add_zero k]
  gamma_unit_right := fun {n} _ => by
    show (⟨(List.ofFn fun _ : Fin n => 1).sum, ()⟩ : Σ _ : Nat, Unit) = ⟨n, ()⟩
    rw [sum_ofFn_one]
  gamma_arity := fun _ _ => rfl
  gamma_assoc := fun f gs H hs h => by
    have e : (List.ofFn fun i => (hs i).1) = (List.ofFn hs).map Sigma.fst :=
      List.map_ofFn.symm
    have e' : (List.ofFn fun i => (hs i).1).sum =
        (List.ofFn fun i => (List.ofFn fun x => (H i x).1).sum).sum := by
      rw [e, h, List.map_flatten, sum_flatten_map, List.map_ofFn, List.map_ofFn]
      refine _root_.congrArg List.sum (_root_.congrArg List.ofFn (funext fun i => ?_))
      show (List.map Sigma.fst (List.ofFn (H i))).sum = _
      rw [List.map_ofFn]
      rfl
    show (⟨_, ()⟩ : Σ _ : Nat, Unit) = ⟨_, ()⟩
    rw [e']

/-! ## Associahedra / Stasheff polytopes -/

/-- Vertices of the associahedron K_n are binary parenthesizations
    of n factors, represented as binary trees with n leaves. -/
inductive StasheffTree : Nat → Type
  | single : StasheffTree 1
  | graft : StasheffTree m → StasheffTree n → StasheffTree (m + n)

namespace StasheffTree

open OperadicStructure (AssocTree)

/-- The number of inner vertices of a tree, that is, of its binary nodes. -/
def innerVertices : StasheffTree n → Nat
  | single => 0
  | graft t₁ t₂ => 1 + t₁.innerVertices + t₂.innerVertices

/-- The number of internal edges of a tree, which are the edges between two inner vertices:
one less than the number of inner vertices, since every inner vertex except the root has one
internal edge below it. -/
def internalEdges (t : StasheffTree n) : Nat :=
  t.innerVertices - 1

/-- A binary tree with `n` leaves has `n - 1` inner vertices. -/
theorem innerVertices_add_one : (t : StasheffTree n) → t.innerVertices + 1 = n
  | single => rfl
  | graft t₁ t₂ => by
      have h₁ := innerVertices_add_one t₁
      have h₂ := innerVertices_add_one t₂
      show 1 + t₁.innerVertices + t₂.innerVertices + 1 = _
      omega

/-- A binary tree with `n` leaves has `n - 2` internal edges. -/
theorem internalEdges_eq (t : StasheffTree n) : t.internalEdges = n - 2 := by
  have h := t.innerVertices_add_one
  show t.innerVertices - 1 = n - 2
  omega

/-- The underlying tree, without the number of leaves in the type. -/
def toTree : StasheffTree n → AssocTree.{0}
  | single => .leaf
  | graft t₁ t₂ => .node t₁.toTree t₂.toTree

end StasheffTree

/-- A single reassociation, anywhere in a tree: `(a b) c` is replaced by `a (b c)`.  These
are the edges of the associahedra, oriented as in the Tamari lattice. -/
inductive Reassociation :
    OperadicStructure.AssocTree.{0} → OperadicStructure.AssocTree.{0} → Prop
  | root (a b c : OperadicStructure.AssocTree) :
      Reassociation (.node (.node a b) c) (.node a (.node b c))
  | left {a a' : OperadicStructure.AssocTree} (b : OperadicStructure.AssocTree) :
      Reassociation a a' → Reassociation (.node a b) (.node a' b)
  | right (a : OperadicStructure.AssocTree) {b b' : OperadicStructure.AssocTree} :
      Reassociation b b' → Reassociation (.node a b) (.node a b')

/-- A reassociation at the root: `t₁ = (a b) c` and `t₂ = a (b c)`.  Despite the name this is
an edge between two vertices of an associahedron and not a face relation, and it leaves out the
reassociations inside a subtree; `Reassociation` has all of them. -/
inductive StasheffFace : StasheffTree n → StasheffTree n → Prop
  | collapse_left {t₁ : StasheffTree a} {t₂ : StasheffTree b} {t₃ : StasheffTree c}
    (h : a + b + c = n)
    (h1 : a + (b + c) = n) :
    StasheffFace
      (h ▸ StasheffTree.graft (StasheffTree.graft t₁ t₂) t₃)
      (h1 ▸ StasheffTree.graft t₁ (StasheffTree.graft t₂ t₃))

/-- The vertices and edges of the associahedron K_n: all bracketings of `n` factors, and all
pairs of bracketings that differ by one reassociation.  Faces of higher dimension are not
recorded. -/
structure Associahedron (n : Nat) where
  /-- Vertices are parenthesizations. -/
  vertices : List (StasheffTree n)
  /-- Edges connect vertices related by a single re-association. -/
  edges : List (StasheffTree n × StasheffTree n)
  /-- Every parenthesization is a vertex. -/
  vertices_complete : ∀ t : StasheffTree n, t ∈ vertices
  /-- The edges are exactly the reassociations. -/
  edges_iff : ∀ s t : StasheffTree n, (s, t) ∈ edges ↔ Reassociation s.toTree t.toTree

/-- The bracketing `(a b) c`. -/
def leftTriple : StasheffTree 3 :=
  StasheffTree.graft (StasheffTree.graft StasheffTree.single StasheffTree.single)
    StasheffTree.single

/-- The bracketing `a (b c)`. -/
def rightTriple : StasheffTree 3 :=
  StasheffTree.graft StasheffTree.single
    (StasheffTree.graft StasheffTree.single StasheffTree.single)

private theorem stasheff_pos : (t : StasheffTree n) → 0 < n
  | .single => Nat.zero_lt_one
  | .graft t₁ _ => Nat.lt_of_lt_of_le (stasheff_pos t₁) (Nat.le_add_right _ _)

private theorem stasheff_one : (t : StasheffTree n) → (h : n = 1) → t.toTree = .leaf
  | .single, _ => rfl
  | .graft t₁ t₂, h => by
      have h₁ := stasheff_pos t₁
      have h₂ := stasheff_pos t₂
      omega

private theorem stasheff_two : (t : StasheffTree n) → (h : n = 2) →
    t.toTree = .node .leaf .leaf
  | .single, h => by omega
  | .graft (m := m) (n := k) t₁ t₂, h => by
      have h₁ := stasheff_pos t₁
      have h₂ := stasheff_pos t₂
      show OperadicStructure.AssocTree.node t₁.toTree t₂.toTree = _
      rw [stasheff_one t₁ (by omega), stasheff_one t₂ (by omega)]

private theorem stasheff_three : (t : StasheffTree n) → (h : n = 3) →
    t.toTree = leftTriple.toTree ∨ t.toTree = rightTriple.toTree
  | .single, h => by omega
  | .graft (m := m) (n := k) t₁ t₂, h => by
      have h₁ := stasheff_pos t₁
      have h₂ := stasheff_pos t₂
      show OperadicStructure.AssocTree.node t₁.toTree t₂.toTree = _ ∨
        OperadicStructure.AssocTree.node t₁.toTree t₂.toTree = _
      by_cases hm : m = 1
      · right
        rw [stasheff_one t₁ hm, stasheff_two t₂ (by omega)]
        rfl
      · left
        rw [stasheff_two t₁ (by omega), stasheff_one t₂ (by omega)]
        rfl

private theorem arity_toTree : (t : StasheffTree n) → t.toTree.arity = n
  | .single => rfl
  | .graft t₁ t₂ => by
      show t₁.toTree.arity + t₂.toTree.arity = _
      rw [arity_toTree t₁, arity_toTree t₂]

private theorem toTree_heq : {m n : Nat} → (s : StasheffTree m) → (t : StasheffTree n) →
    s.toTree = t.toTree → m = n ∧ HEq s t
  | _, _, .single, .single, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .single, .graft _ _, h => OperadicStructure.AssocTree.noConfusion h
  | _, _, .graft _ _, .single, h => OperadicStructure.AssocTree.noConfusion h
  | _, _, .graft s₁ s₂, .graft t₁ t₂, h => by
      injection h with h₁ h₂
      obtain ⟨rfl, e₁⟩ := toTree_heq s₁ t₁ h₁
      obtain ⟨rfl, e₂⟩ := toTree_heq s₂ t₂ h₂
      obtain rfl := eq_of_heq e₁
      obtain rfl := eq_of_heq e₂
      exact ⟨rfl, HEq.rfl⟩

/-- A bracketing is determined by its underlying tree. -/
theorem StasheffTree.toTree_injective {s t : StasheffTree n} (h : s.toTree = t.toTree) :
    s = t := eq_of_heq (toTree_heq s t h).2

theorem triple_cases (t : StasheffTree 3) : t = leftTriple ∨ t = rightTriple :=
  (stasheff_three t rfl).imp StasheffTree.toTree_injective StasheffTree.toTree_injective

theorem leftTriple_ne_rightTriple : leftTriple ≠ rightTriple := by
  intro h
  have h' := _root_.congrArg StasheffTree.toTree h
  injection h' with h' _
  exact OperadicStructure.AssocTree.noConfusion h'

private theorem reassociation_left_right :
    Reassociation leftTriple.toTree rightTriple.toTree := .root _ _ _

private theorem not_reassociation_leaf {t : OperadicStructure.AssocTree} :
    ¬ Reassociation .leaf t := by
  intro h; cases h

private theorem not_reassociation_pair {t : OperadicStructure.AssocTree} :
    ¬ Reassociation (.node .leaf .leaf) t := by
  intro h
  cases h with
  | left _ h => exact not_reassociation_leaf h
  | right _ h => exact not_reassociation_leaf h

private theorem not_reassociation_left_left :
    ¬ Reassociation (.node (.node .leaf .leaf) .leaf) (.node (.node .leaf .leaf) .leaf) := by
  intro h
  cases h with
  | left _ h => exact not_reassociation_pair h
  | right _ h => exact not_reassociation_leaf h

private theorem not_reassociation_right {t : OperadicStructure.AssocTree} :
    ¬ Reassociation (.node .leaf (.node .leaf .leaf)) t := by
  intro h
  cases h with
  | left _ h => exact not_reassociation_leaf h
  | right _ h => exact not_reassociation_pair h

/-- K₃ is an interval: its vertices are `(a b) c` and `a (b c)`, and one edge joins them. -/
def K3 : Associahedron 3 where
  vertices := [leftTriple, rightTriple]
  edges := [(leftTriple, rightTriple)]
  vertices_complete := fun t => by
    rcases triple_cases t with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  edges_iff := fun s t => by
    rw [List.mem_singleton]
    constructor
    · intro h
      injection h with h₁ h₂
      subst h₁; subst h₂
      exact reassociation_left_right
    · intro h
      rcases triple_cases s with rfl | rfl
      · rcases triple_cases t with rfl | rfl
        · exact absurd h not_reassociation_left_left
        · rfl
      · exact absurd h not_reassociation_right

/-! ## Endomorphism operad -/

/-- The endomorphism operad End(X): operations of arity n are functions
    X^n → X. -/
noncomputable def EndomorphismOperad (X : Type u) : CleanOperad where
  ops := fun n => (Fin n → X) → X
  unit := fun v => v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_refl 1)⟩
  action := fun σ f v => f (v ∘ σ.toFun)
  action_id := fun f => by
    ext v; simp [Perm.id]
  action_comp := fun σ τ f => by
    ext v; simp [Perm.comp]; rfl
  comp := fun θ _ φ e v => θ (fun j => φ j (fun i => v (e.toFun j i)))
  comp_relabel := fun _ _ _ _ _ => rfl
  comp_inner := fun _ _ _ _ _ => rfl
  comp_outer := fun _ _ _ _ _ => rfl
  unit_comp := fun θ e h => funext fun v =>
    _root_.congrArg θ (funext fun i => _root_.congrArg v (h 0 i))
  comp_unit := fun θ e h => funext fun v =>
    _root_.congrArg θ (funext fun j => _root_.congrArg v (h j 0))
  comp_assoc := fun θ k φ e l ψ e' K d e'' h => funext fun v =>
    _root_.congrArg θ (funext fun j => _root_.congrArg (φ j) (funext fun i =>
      _root_.congrArg (ψ (e.toFun j i)) (funext fun y => _root_.congrArg v (h j i y).symm)))

/-- The identity in End(X) extracts the unique input. -/
theorem endomorphism_unit_spec (X : Type u) (v : Fin 1 → X) :
    (EndomorphismOperad X).unit v = v ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Path witnessing that the endomorphism operad unit is projection. -/
noncomputable def endomorphism_unit_path (X : Type u) (v : Fin 1 → X) :
    Path ((EndomorphismOperad X).unit v) (v ⟨0, Nat.zero_lt_one⟩) :=
  Path.refl _

/-! ## Operad ideals -/

/-- An ideal of an operad of sets: a collection of operations that is closed under the
symmetric groups, and that contains a composite as soon as it contains the outer operation or
one of the inner ones. -/
structure OperadIdeal (O : CleanOperad) where
  /-- The ideal at each arity. -/
  mem : {n : Nat} → O.ops n → Prop
  /-- The ideal is closed under symmetric group action. -/
  action_closed : {n : Nat} → (σ : Perm n) → (θ : O.ops n) →
    mem θ → mem (O.action σ θ)
  /-- A composite is in the ideal if the outer operation is. -/
  comp_outer_closed : {n N : Nat} → (θ : O.ops n) → (k : Fin n → Nat) →
    (φ : ∀ j, O.ops (k j)) → (e : InputLabelling k N) →
    mem θ → mem (O.comp θ k φ e)
  /-- A composite is in the ideal if one of the inner operations is. -/
  comp_inner_closed : {n N : Nat} → (θ : O.ops n) → (k : Fin n → Nat) →
    (φ : ∀ j, O.ops (k j)) → (e : InputLabelling k N) → (j : Fin n) →
    mem (φ j) → mem (O.comp θ k φ e)

/-- The empty ideal. -/
noncomputable def OperadIdeal.zero (O : CleanOperad) : OperadIdeal O where
  mem := fun _ => False
  action_closed := fun _ _ h => h
  comp_outer_closed := fun _ _ _ _ h => h
  comp_inner_closed := fun _ _ _ _ _ h => h

/-- The whole ideal: everything is in the ideal. -/
noncomputable def OperadIdeal.whole (O : CleanOperad) : OperadIdeal O where
  mem := fun _ => True
  action_closed := fun _ _ _ => trivial
  comp_outer_closed := fun _ _ _ _ _ => trivial
  comp_inner_closed := fun _ _ _ _ _ _ => trivial

/-- An ideal that contains the unit contains every operation. -/
theorem OperadIdeal.mem_of_unit {O : CleanOperad} (I : OperadIdeal O) (h : I.mem O.unit)
    {n : Nat} (θ : O.ops n) : I.mem θ := by
  let e : InputLabelling (fun _ : Fin 1 => n) n :=
    { toFun := fun _ i => i
      inj := fun {j i j' i'} h => by
        obtain rfl := Subsingleton.elim j j'
        have h' : i = i' := h
        rw [h']
      surj := fun x => ⟨0, x, rfl⟩ }
  have h' := I.comp_outer_closed O.unit (fun _ => n) (fun _ => θ) e h
  rwa [O.unit_comp θ e fun _ _ => rfl] at h'

/-! ## Operad morphism composition laws -/

/-- Composition of operad morphisms is associative. -/
theorem OperadMorphism.comp_assoc {O P Q R : CleanOperad}
    (h : OperadMorphism Q R) (g : OperadMorphism P Q) (f : OperadMorphism O P) :
    OperadMorphism.comp h (OperadMorphism.comp g f) =
    OperadMorphism.comp (OperadMorphism.comp h g) f := rfl

/-- Path-valued associativity of operad morphism composition. -/
noncomputable def OperadMorphism.comp_assoc_path {O P Q R : CleanOperad}
    (h : OperadMorphism Q R) (g : OperadMorphism P Q) (f : OperadMorphism O P) :
    Path (OperadMorphism.comp h (OperadMorphism.comp g f))
         (OperadMorphism.comp (OperadMorphism.comp h g) f) :=
  Path.refl _

/-- Path-valued left identity for operad morphism composition. -/
noncomputable def OperadMorphism.comp_id_left_path {O P : CleanOperad}
    (f : OperadMorphism O P) :
    Path (OperadMorphism.comp (OperadMorphism.id P) f) f :=
  Path.stepChain (OperadMorphism.id_comp_law f)

/-- Path-valued right identity for operad morphism composition. -/
noncomputable def OperadMorphism.comp_id_right_path {O P : CleanOperad}
    (f : OperadMorphism O P) :
    Path (OperadMorphism.comp f (OperadMorphism.id O)) f :=
  Path.stepChain (OperadMorphism.comp_id_law f)

/-- Coherence from associativity and unit laws. -/
noncomputable def OperadMorphism.comp_assoc_unit_path {O Q R : CleanOperad}
    (h : OperadMorphism Q R) (f : OperadMorphism O Q) :
    Path (OperadMorphism.comp h (OperadMorphism.comp (OperadMorphism.id Q) f))
         (OperadMorphism.comp h f) :=
  Path.trans
    (OperadMorphism.comp_assoc_path h (OperadMorphism.id Q) f)
    (Path.stepChain (by
      simp [OperadMorphism.comp_id_law]))

/-! ## Operadic module -/

/-- An algebra over the operad `O` with a zero and an addition on its carrier: the operations
act, compatibly with the unit, with composition and with the symmetric groups.  The addition is
not related to the action.  This is the usual notion of an algebra; "module over an operad" in
the literature means something else. -/
structure OperadModule (O : CleanOperad) where
  /-- The carrier type. -/
  carrier : Type v
  /-- Zero element. -/
  zero : carrier
  /-- Addition. -/
  add : carrier → carrier → carrier
  /-- The action map. -/
  act : {n : Nat} → O.ops n → (Fin n → carrier) → carrier
  /-- Adding zero on the left. -/
  add_zero_left : ∀ x, add zero x = x
  /-- Adding zero on the right. -/
  add_zero_right : ∀ x, add x zero = x
  /-- Equivariance of the action. -/
  equivariant : {n : Nat} → ∀ (σ : Perm n) (θ : O.ops n) (xs : Fin n → carrier),
    act (O.action σ θ) xs = act θ (xs ∘ σ.toFun)
  /-- The unit acts as the identity. -/
  act_unit : ∀ x : carrier, act O.unit (fun _ => x) = x
  /-- A composite acts by substitution. -/
  act_comp : {n N : Nat} → ∀ (θ : O.ops n) (k : Fin n → Nat) (φ : ∀ j, O.ops (k j))
    (e : InputLabelling k N) (xs : Fin N → carrier),
    act (O.comp θ k φ e) xs = act θ (fun j => act (φ j) (fun i => xs (e.toFun j i)))

/-- Path-valued addition-zero laws. -/
noncomputable def OperadModule.add_zero_left_path {O : CleanOperad} (M : OperadModule O)
    (x : M.carrier) :
    Path (M.add M.zero x) x :=
  Path.stepChain (M.add_zero_left x)

/-- Zero is a right unit for addition in a module over an operad. -/
noncomputable def OperadModule.add_zero_right_path {O : CleanOperad} (M : OperadModule O)
    (x : M.carrier) :
    Path (M.add x M.zero) x :=
  Path.stepChain (M.add_zero_right x)

/-! ## Additional computation lemmas -/

theorem ColoredOperad.comp_id_left_path_eq_stepChain {C : Type u} (O : ColoredOperad C)
    {inputs : List C} {output : C} (f : O.ops inputs output) :
    O.comp_id_left_path f =
      Path.stepChain (O.comp_id_left f (List.append_nil inputs).symm) := rfl

theorem ColoredOperad.comp_id_right_path_eq_stepChain {C : Type u} (O : ColoredOperad C)
    {c : C} {output : C} (f : O.ops [c] output) :
    O.comp_id_right_path f = Path.stepChain (O.comp_id_right [] [] rfl rfl f) := rfl

theorem NSOperad.gamma_unit_left_path_eq_stepChain (O : NSOperad) {k : Nat} (f : O.ops k) :
    O.gamma_unit_left_path f = Path.stepChain (O.gamma_unit_left f) := rfl

theorem NSOperad.gamma_unit_right_path_eq_stepChain (O : NSOperad) {n : Nat} (f : O.ops n) :
    O.gamma_unit_right_path f = Path.stepChain (O.gamma_unit_right f) := rfl

theorem StasheffTree.internalEdges_single :
    StasheffTree.internalEdges StasheffTree.single = 0 := rfl

/-- The internal edges of a graft correspond to the inner vertices of the two parts: below
each of these vertices there is one. -/
theorem StasheffTree.internalEdges_graft (t₁ : StasheffTree m) (t₂ : StasheffTree n) :
    StasheffTree.internalEdges (StasheffTree.graft t₁ t₂) =
      StasheffTree.innerVertices t₁ + StasheffTree.innerVertices t₂ := by
  show 1 + t₁.innerVertices + t₂.innerVertices - 1 = _
  omega

/-- K₃ has one edge, from `(a b) c` to `a (b c)`. -/
theorem K3_edges : K3.edges = [(leftTriple, rightTriple)] := rfl

theorem endomorphism_unit_path_eq_refl (X : Type u) (v : Fin 1 → X) :
    endomorphism_unit_path X v = Path.refl (v ⟨0, Nat.zero_lt_one⟩) := rfl

theorem OperadIdeal.zero_mem_iff_false (O : CleanOperad) {n : Nat} (θ : O.ops n) :
    (OperadIdeal.zero O).mem θ ↔ False :=
  Iff.rfl

theorem OperadIdeal.whole_mem_iff_true (O : CleanOperad) {n : Nat} (θ : O.ops n) :
    (OperadIdeal.whole O).mem θ ↔ True :=
  Iff.rfl




theorem OperadModule.add_zero_left_path_eq_stepChain {O : CleanOperad}
    (M : OperadModule O) (x : M.carrier) :
    M.add_zero_left_path x = Path.stepChain (M.add_zero_left x) := rfl

theorem OperadModule.add_zero_right_path_eq_stepChain {O : CleanOperad}
    (M : OperadModule O) (x : M.carrier) :
    M.add_zero_right_path x = Path.stepChain (M.add_zero_right x) := rfl

end OperadPaths
end Algebra
end Path
end ComputationalPaths
