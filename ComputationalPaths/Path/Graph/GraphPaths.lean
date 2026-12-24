/-
# Simple graphs, walks and paths between vertices

Simple graphs given by a symmetric, irreflexive relation on vertices, with walks,
connectivity, graph morphisms, subgraphs, complements, proper colorings and independent sets.

Walks are not computational paths.  A walk is a list of vertices in which neighbours are
adjacent, and it can join different vertices.  A `Path a b` between vertices says that
`a = b`; the lemmas about such paths don't mention edges.

## Key Constructions

| Definition/Theorem                | Description                                    |
|-----------------------------------|------------------------------------------------|
| `Graph`                           | Simple graph given by its adjacency relation   |
| `Walk`                            | List of vertices, neighbours being adjacent    |
| `Connected`                       | Existence of a walk between two vertices       |
| `not_connected_of_edgeless`       | Without edges, only equal vertices are connected |
| `GraphMorphism`                   | Maps of vertices that keep adjacency           |
| `Subgraph`                        | Vertices and edges chosen from a graph         |
| `ProperColoring`, `IndependentSet`| Colorings, and sets without edges              |
| `colorClass_independent`          | Color classes are independent                  |
| `chromaticBound_mono`             | `k`-colorable graphs are `m`-colorable, `k ≤ m`|
| `not_chromaticBound_one`          | A graph with an edge isn't 1-colorable         |

## References

- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths", SAJL 2016
- Diestel, "Graph Theory" (5th edition)
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths.Path.Graph.GraphPaths

open ComputationalPaths.Path

universe u v

/-! ## Graph definition -/

/-- A simple graph on the vertices V: a symmetric adjacency relation without loops. -/
structure Graph (V : Type u) where
  adj : V → V → Prop
  adj_symm : ∀ {u v : V}, adj u v → adj v u
  adj_irrefl : ∀ (v : V), ¬ adj v v

/-- Two vertices and a Boolean mark.  No graph is involved, so the mark is not checked
against an adjacency relation. -/
structure EdgeStep (V : Type u) where
  src : V
  tgt : V
  adj_witness : Bool  -- unchecked mark

/-- Neighbours in the list are related by `adj`. -/
def Consecutive {V : Type u} (adj : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: l => adj u v ∧ Consecutive adj (v :: l)

/-- A walk in a graph from `s` to `t`: a list of vertices that starts at `s` and ends at `t`,
with an edge between any two neighbours in the list (Diestel, Section 1.3). -/
structure Walk {V : Type u} (G : Graph V) (s t : V) where
  vertices : List V
  start_eq : Path (vertices.head?) (some s)
  end_eq : Path (vertices.getLast?) (some t)
  edges : Consecutive G.adj vertices

/-- The trivial walk staying at one vertex. -/
noncomputable def Walk.trivial {V : Type u} (G : Graph V) (v : V) : Walk G v v :=
  { vertices := [v]
    start_eq := Path.refl (some v)
    end_eq := Path.refl (some v)
    edges := True.intro }

/-- The walk along one edge. -/
noncomputable def Walk.ofAdj {V : Type u} {G : Graph V} {u v : V} (h : G.adj u v) :
    Walk G u v :=
  { vertices := [u, v]
    start_eq := Path.refl (some u)
    end_eq := Path.refl (some v)
    edges := ⟨h, True.intro⟩ }

/-- Walk length as number of edges. -/
noncomputable def Walk.length {V : Type u} {G : Graph V} {s t : V} (w : Walk G s t) : Nat :=
  w.vertices.length - 1

/-- Connectivity: two vertices are connected if a walk exists. -/
noncomputable def Connected {V : Type u} (G : Graph V) (s t : V) : Prop :=
  Nonempty (Walk G s t)

/-- A graph is fully connected if all vertex pairs are connected. -/
noncomputable def FullyConnected {V : Type u} (G : Graph V) : Prop :=
  ∀ (s t : V), Connected G s t

/-! ## Step and Path constructions for edges -/

/-- Build a computational Step from an equality of vertex values. -/
noncomputable def vertexStep {V : Type u} {a b : V} (h : a = b) : Step V :=
  Step.mk a b h

/-- Build a computational Path from a vertex equality. -/
noncomputable def vertexPath {V : Type u} {a b : V} (h : a = b) : Path a b :=
  Path.mk [Step.mk _ _ h] h

/-- Path from vertex to itself via reflexivity. -/
noncomputable def vertexRefl {V : Type u} (v : V) : Path v v :=
  Path.refl v

/-! ## Graph morphisms -/

/-- A graph morphism: a map of the vertices that keeps adjacency. -/
structure GraphMorphism {V : Type u} {W : Type v}
    (G : Graph V) (H : Graph W) where
  mapV : V → W
  preserves_adj : ∀ {u v : V}, G.adj u v → H.adj (mapV u) (mapV v)

/-- Identity graph morphism. -/
noncomputable def GraphMorphism.id {V : Type u} (G : Graph V) : GraphMorphism G G :=
  { mapV := fun v => v
    preserves_adj := fun h => h }

/-- Composition of graph morphisms. -/
noncomputable def GraphMorphism.comp {V : Type u} {W : Type v} {X : Type u}
    {G : Graph V} {H : Graph W} {K : Graph X}
    (f : GraphMorphism G H) (g : GraphMorphism H K) : GraphMorphism G K :=
  { mapV := fun v => g.mapV (f.mapV v)
    preserves_adj := fun h => g.preserves_adj (f.preserves_adj h) }

/-- A morphism maps each entry of the trace of a path between vertices. -/
theorem morphism_congrArg_coherence {V : Type u} {W : Type v}
    {G : Graph V} {H : Graph W}
    (f : GraphMorphism G H) {a b : V} (p : Path a b) :
    (Path.congrArg f.mapV p).steps = p.steps.map (Step.map f.mapV) :=
  rfl

/-! ## Subgraph -/

/-- A subgraph: some of the vertices, and some of the edges between them. -/
structure Subgraph {V : Type u} (G : Graph V) where
  vertexPred : V → Prop
  adj : V → V → Prop
  adj_symm : ∀ {u v : V}, adj u v → adj v u
  adj_sub : ∀ {u v : V}, adj u v → G.adj u v
  adj_vertex : ∀ {u v : V}, adj u v → vertexPred u

/-- An edge of a subgraph is an edge of the graph, and its ends are vertices of the
subgraph. -/
theorem subgraph_adj_inherited {V : Type u} {G : Graph V} (S : Subgraph G)
    {u v : V} (h : S.adj u v) :
    G.adj u v ∧ S.vertexPred u ∧ S.vertexPred v :=
  ⟨S.adj_sub h, S.adj_vertex h, S.adj_vertex (S.adj_symm h)⟩

/-- Full subgraph (all vertices and all edges). -/
noncomputable def fullSubgraph {V : Type u} (G : Graph V) : Subgraph G :=
  { vertexPred := fun _ => True
    adj := G.adj
    adj_symm := G.adj_symm
    adj_sub := fun h => h
    adj_vertex := fun _ => True.intro }

/-- The subgraph induced by a set of vertices: all edges of the graph between them. -/
def inducedSubgraph {V : Type u} (G : Graph V) (P : V → Prop) : Subgraph G :=
  { vertexPred := P
    adj := fun u v => P u ∧ P v ∧ G.adj u v
    adj_symm := fun ⟨hu, hv, h⟩ => ⟨hv, hu, G.adj_symm h⟩
    adj_sub := fun h => h.2.2
    adj_vertex := fun h => h.1 }

/-- The subgraph with all vertices and no edges. -/
def edgelessSubgraph {V : Type u} (G : Graph V) : Subgraph G :=
  { vertexPred := fun _ => True
    adj := fun _ _ => False
    adj_symm := fun h => h
    adj_sub := fun h => h.elim
    adj_vertex := fun h => h.elim }

/-- The same vertices can carry different subgraphs. -/
theorem fullSubgraph_ne_edgeless {V : Type u} {G : Graph V} {u v : V} (h : G.adj u v) :
    fullSubgraph G ≠ edgelessSubgraph G := by
  intro he
  have : (edgelessSubgraph G).adj u v := he ▸ (h : (fullSubgraph G).adj u v)
  exact this

/-! ## Degree and neighborhood -/

/-- Neighborhood predicate. -/
noncomputable def neighborhood {V : Type u} (G : Graph V) (v : V) : V → Prop :=
  fun u => G.adj v u

/-- Neighborhood symmetry: if u is in N(v), then v is in N(u). -/
theorem neighborhood_symm {V : Type u} (G : Graph V) (u v : V) :
    neighborhood G v u → neighborhood G u v :=
  G.adj_symm

/-! ## Path-theoretic properties -/

/-- Reflexivity: every vertex is connected to itself. -/
theorem connected_refl {V : Type u} (G : Graph V) (v : V) :
    Connected G v v :=
  ⟨Walk.trivial G v⟩

/-- Adjacent vertices are connected. -/
theorem connected_of_adj {V : Type u} {G : Graph V} {u v : V} (h : G.adj u v) :
    Connected G u v :=
  ⟨Walk.ofAdj h⟩

/-- In a graph without edges, different vertices aren't connected. -/
theorem not_connected_of_edgeless {V : Type u} {G : Graph V} (hG : ∀ u v, ¬ G.adj u v)
    {s t : V} (hne : s ≠ t) : ¬ Connected G s t := by
  rintro ⟨vertices, hs, ht, hw⟩
  have hs := hs.toEq
  have ht := ht.toEq
  match vertices, hs, ht, hw with
  | [_], hs, ht, _ => exact hne (Option.some.inj (hs.symm.trans ht))
  | _ :: _ :: _, _, _, hw => exact hG _ _ hw.1

/-- A graph without edges on two or more vertices isn't fully connected. -/
theorem not_fullyConnected_of_edgeless {V : Type u} {G : Graph V}
    (hG : ∀ u v, ¬ G.adj u v) {s t : V} (hne : s ≠ t) : ¬ FullyConnected G :=
  fun h => not_connected_of_edgeless hG hne (h s t)

/-- Trivial walk has length 0. -/
theorem trivial_walk_length {V : Type u} (G : Graph V) (v : V) :
    (Walk.trivial G v).length = 0 := by
  simp [Walk.length, Walk.trivial]

/-- The equality of a composite path is the composite of the equalities. -/
theorem path_trans_coherence {V : Type u} {a b c : V}
    (p : Path a b) (q : Path b c) :
    (Path.trans p q).proof = p.proof.trans q.proof :=
  rfl

/-- The equality of an inverse path is the inverse equality. -/
theorem path_symm_coherence {V : Type u} {a b : V}
    (p : Path a b) :
    (Path.symm p).proof = p.proof.symm :=
  rfl

/-- Identity morphism preserves vertex equality paths. -/
theorem id_morphism_preserves_path {V : Type u} (G : Graph V) {a b : V}
    (p : Path a b) :
    Path.congrArg (GraphMorphism.id G).mapV p = p := by
  simp [GraphMorphism.id]

/-- Composition of morphisms respects congrArg. -/
theorem comp_morphism_congrArg {V : Type u} {W : Type v} {X : Type u}
    {G : Graph V} {H : Graph W} {K : Graph X}
    (f : GraphMorphism G H) (g : GraphMorphism H K)
    {a b : V} (p : Path a b) :
    Path.congrArg (GraphMorphism.comp f g).mapV p =
    Path.congrArg g.mapV (Path.congrArg f.mapV p) := by
  simp [GraphMorphism.comp]
  rfl

/-- Transport along a vertex path and back is the identity. -/
theorem transport_vertex_path {V : Type u} {D : V → Type v}
    {a b : V} (p : Path a b) (x : D a) :
    Path.transport (Path.symm p) (Path.transport p x) = x := by
  cases p with
  | mk _ h => cases h; rfl

/-- congrArg distributes over trans for graph morphisms. -/
theorem congrArg_trans_graph {V : Type u} {W : Type v}
    {G : Graph V} {H : Graph W}
    (f : GraphMorphism G H)
    {a b c : V} (p : Path a b) (q : Path b c) :
    Path.congrArg f.mapV (Path.trans p q) =
    Path.trans (Path.congrArg f.mapV p) (Path.congrArg f.mapV q) := by
  simp

/-- congrArg distributes over symm for graph morphisms. -/
theorem congrArg_symm_graph {V : Type u} {W : Type v}
    {G : Graph V} {H : Graph W}
    (f : GraphMorphism G H)
    {a b : V} (p : Path a b) :
    Path.congrArg f.mapV (Path.symm p) =
    Path.symm (Path.congrArg f.mapV p) := by
  simp

/-! ## Complement graph -/

/-- The complement graph: edges where the original has none. -/
noncomputable def complementGraph {V : Type u} [DecidableEq V] (G : Graph V)
    (_adj_dec : ∀ u v, Decidable (G.adj u v)) : Graph V :=
  { adj := fun u v => u ≠ v ∧ ¬ G.adj u v
    adj_symm := fun ⟨hne, hnadj⟩ => ⟨fun h => hne h.symm, fun h => hnadj (G.adj_symm h)⟩
    adj_irrefl := fun _v ⟨hne, _⟩ => hne rfl }

/-- Adjacent vertices aren't adjacent in the complement. -/
theorem complement_adj_not_adj {V : Type u} [DecidableEq V] (G : Graph V)
    (adj_dec : ∀ u v, Decidable (G.adj u v))
    {u v : V} (_hne : u ≠ v) (h : G.adj u v) :
    ¬ (complementGraph G adj_dec).adj u v := by
  intro ⟨_, hnadj⟩
  exact hnadj h

/-- In the complement, non-adjacent distinct vertices become adjacent. -/
theorem complement_non_adj {V : Type u} [DecidableEq V] (G : Graph V)
    (adj_dec : ∀ u v, Decidable (G.adj u v))
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.adj u v) :
    (complementGraph G adj_dec).adj u v :=
  ⟨hne, hnadj⟩

/-! ## Walk step count and Path step coherence -/

/-- Step count of refl path is zero. -/
theorem refl_step_count {V : Type u} (v : V) :
    (Path.refl v).steps.length = 0 := by
  simp

/-- Step count of trans path is sum. -/
theorem trans_step_count {V : Type u} {a b c : V}
    (p : Path a b) (q : Path b c) :
    (Path.trans p q).steps.length = p.steps.length + q.steps.length := by
  simp [Path.trans, List.length_append]

/-- Step count of symm path equals original. -/
theorem symm_step_count {V : Type u} {a b : V}
    (p : Path a b) :
    (Path.symm p).steps.length = p.steps.length := by
  simp [Path.symm, List.length_map, List.length_reverse]

/-- congrArg preserves step count. -/
theorem congrArg_step_count {V : Type u} {W : Type v}
    (f : V → W) {a b : V} (p : Path a b) :
    (Path.congrArg f p).steps.length = p.steps.length := by
  simp [Path.congrArg, List.length_map]

/-- Double symmetry is identity. -/
theorem symm_symm_graph {V : Type u} {a b : V} (p : Path a b) :
    Path.symm (Path.symm p) = p :=
  Path.symm_symm p

/-- Trans with refl is identity (left). -/
theorem trans_refl_left_graph {V : Type u} {a b : V} (p : Path a b) :
    Path.trans (Path.refl a) p = p := by
  simp

/-- Trans with refl is identity (right). -/
theorem trans_refl_right_graph {V : Type u} {a b : V} (p : Path a b) :
    Path.trans p (Path.refl b) = p := by
  simp

/-- Associativity of trans for graph vertex paths. -/
theorem trans_assoc_graph {V : Type u} {a b c d : V}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.trans (Path.trans p q) r = Path.trans p (Path.trans q r) := by
  simp

/-! ## Colorings and independent sets -/

/-- A proper coloring with colors in `C`: adjacent vertices have different colors. -/
structure ProperColoring {V : Type u} (G : Graph V) (C : Type v) where
  color : V → C
  proper : ∀ {u v : V}, G.adj u v → color u ≠ color v

/-- An independent set: no two of its vertices are adjacent. -/
structure IndependentSet {V : Type u} (G : Graph V) where
  vertices : V → Prop
  independent : ∀ {u v : V}, vertices u → vertices v → ¬ G.adj u v

/-- The color class of `c`: the vertices with color `c`. -/
def colorClass {V : Type u} {C : Type v} {G : Graph V} (col : ProperColoring G C) (c : C) :
    V → Prop :=
  fun v => col.color v = c

/-- No two vertices of a color class are adjacent. -/
theorem colorClass_independent {V : Type u} {C : Type v} {G : Graph V}
    (col : ProperColoring G C) (c : C) {u v : V} (hu : colorClass col c u)
    (hv : colorClass col c v) : ¬ G.adj u v :=
  fun h => col.proper h (hu.trans hv.symm)

/-- A color class as an independent set. -/
def colorClassIndependent {V : Type u} {C : Type v} {G : Graph V} (col : ProperColoring G C)
    (c : C) : IndependentSet G where
  vertices := colorClass col c
  independent := colorClass_independent col c

/-- A proper coloring with `k` colors. -/
structure KColoring {V : Type u} (G : Graph V) (k : Nat) where
  col : ProperColoring G (Fin k)

/-- The graph is `k`-colorable: the chromatic number is at most `k`. -/
def chromaticBound {V : Type u} (G : Graph V) (k : Nat) : Prop :=
  Nonempty (KColoring G k)

/-- A coloring with `k` colors is one with `m` colors if `k ≤ m`. -/
def KColoring.castLE {V : Type u} {G : Graph V} {k m : Nat} (h : KColoring G k) (hkm : k ≤ m) :
    KColoring G m :=
  ⟨{ color := fun v => (h.col.color v).castLE hkm
     proper := fun hadj heq => h.col.proper hadj (Fin.ext (_root_.congrArg Fin.val heq :)) }⟩

/-- A `k`-colorable graph is `m`-colorable for `k ≤ m`. -/
theorem chromaticBound_mono {V : Type u} {G : Graph V} {k m : Nat} (h : chromaticBound G k)
    (hkm : k ≤ m) : chromaticBound G m :=
  h.elim fun c => ⟨c.castLE hkm⟩

/-- A coloring with `k` colors is one with `k + 1` colors. -/
def chromatic_monotone {V : Type u} {G : Graph V} {k : Nat} (h : KColoring G k) :
    KColoring G (k + 1) :=
  h.castLE (Nat.le_succ k)

/-- A graph with an edge isn't 1-colorable. -/
theorem not_chromaticBound_one {V : Type u} {G : Graph V} {u v : V} (h : G.adj u v) :
    ¬ chromaticBound G 1 :=
  fun ⟨c⟩ => c.col.proper h (Subsingleton.elim _ _)

end ComputationalPaths.Path.Graph.GraphPaths
