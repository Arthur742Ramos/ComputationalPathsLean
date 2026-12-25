/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Derivation
import ComputationalPaths.Path.TypeTheory.TypedPath.Torus
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel

/-!
# Counting the cells of a derivation

A derivation uses cells, each at a place.  Seen from the vertex `v` where the paths start, a
place is an arrow of the presented groupoid from `v` to the start of the cell.  In topological
terms, a cell at a place is a cell of the universal cover.

* `Chain X I v`: integer counts, with finite support, of items at places seen from `v`.
  The items are the cells or the edges of `X`.
* `uses d`: how often the derivation `d` uses each cell at each place, with sign.
* `edges p`: how often the base path `p` runs through each edge at each place, with sign.
* `boundary`: the boundary of a count of cells, a count of edges.
* `DerivEq.uses_eq`: equal derivations have the same counts.
* `boundary_uses`: the boundary of `uses d`, for `d : Deriv X p q`, is `edges p - edges q`.

`Exact.lean` proves the converses.
-/

namespace ComputationalPaths

open TypedPath

universe u

namespace TwoComplex

variable {X : TwoComplex.{u}}

variable (X) in
/-- Arrows of the presented groupoid: base paths up to the groupoid laws and the cells. -/
abbrev Arrow (v w : X.graph.Vertex) : Type u := X.rel.Class v w

variable (X) in
/-- An item at a place seen from `v`: an arrow from `v` to the start of the item. -/
structure At (I : X.graph.Vertex → X.graph.Vertex → Type u) (v : X.graph.Vertex) where
  /-- The start of the item. -/
  dom : X.graph.Vertex
  /-- The end of the item. -/
  cod : X.graph.Vertex
  /-- The item. -/
  item : I dom cod
  /-- The place. -/
  arrow : X.Arrow v dom

variable (X) in
/-- Integer counts of items at places, with finite support. -/
abbrev Chain (I : X.graph.Vertex → X.graph.Vertex → Type u) (v : X.graph.Vertex) : Type u :=
  X.At I v →₀ ℤ

section Arrows

variable {v w x y : X.graph.Vertex}

/-- The arrow of a base path. -/
abbrev arr (p : BasePath X.graph v w) : X.Arrow v w := Relations.Class.mk p

theorem arr_eq_iff {p q : BasePath X.graph v w} : arr p = arr q ↔ BaseEqR X.rel p q :=
  Relations.Class.mk_eq_iff

theorem arr_law {p q : BasePath X.graph v w} (h : BaseEq p q) : arr p = arr q :=
  arr_eq_iff.2 (.law h)

/-- The two ends of a derivation are the same arrow. -/
theorem Deriv.arr_eq {p q : BasePath X.graph v w} (d : Deriv X p q) : arr p = arr q :=
  arr_eq_iff.2 (nonempty_deriv_iff.1 ⟨d⟩)

theorem arrow_assoc (f : X.Arrow v w) (g : X.Arrow w x) (h : X.Arrow x y) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  induction f using Quotient.ind; induction g using Quotient.ind; induction h using Quotient.ind
  exact arr_law (.assoc _ _ _)

theorem arrow_refl_trans (f : X.Arrow v w) : (arr (.refl v)).trans f = f := by
  induction f using Quotient.ind; exact arr_law (.refl_trans _)

theorem arrow_trans_refl (f : X.Arrow v w) : f.trans (arr (.refl w)) = f := by
  induction f using Quotient.ind; exact arr_law (.trans_refl _)

end Arrows

/-! ## Moving the point of view -/

variable {I : X.graph.Vertex → X.graph.Vertex → Type u} {u v w x : X.graph.Vertex}

/-- See an item at a place from the start of an arrow. -/
def At.move (g : X.Arrow u v) (s : X.At I v) : X.At I u := ⟨s.dom, s.cod, s.item, g.trans s.arrow⟩

/-- See a count from the start of an arrow. -/
noncomputable def shift (g : X.Arrow u v) : X.Chain I v →+ X.Chain I u :=
  Finsupp.mapDomain.addMonoidHom (At.move g)

@[simp] theorem shift_single (g : X.Arrow u v) (s : X.At I v) (n : ℤ) :
    shift g (Finsupp.single s n) = Finsupp.single (s.move g) n := Finsupp.mapDomain_single

theorem shift_shift (g : X.Arrow u v) (h : X.Arrow v w) (c : X.Chain I w) :
    shift g (shift h c) = shift (g.trans h) c := by
  refine DFunLike.congr_fun (f := (shift g).comp (shift h)) (Finsupp.addHom_ext fun s n => ?_) c
  simp [At.move, arrow_assoc]

@[simp] theorem shift_refl (c : X.Chain I v) : shift (arr (.refl v)) c = c := by
  refine DFunLike.congr_fun (g := AddMonoidHom.id _) (Finsupp.addHom_ext fun s n => ?_) c
  simp [At.move, arrow_refl_trans]

theorem shift_arr_trans (p : BasePath X.graph u v) (q : BasePath X.graph v w)
    (c : X.Chain I w) : shift (arr p) (shift (arr q) c) = shift (arr (p.trans q)) c :=
  shift_shift _ _ _

theorem shift_eq_self {p : BasePath X.graph v v} (h : BaseEq p (.refl v)) (c : X.Chain I v) :
    shift (arr p) c = c := by rw [arr_law h, shift_refl]

/-! ## Counting edges -/

/-- How often a base path runs through each edge at each place. -/
noncomputable def edges : {v w : X.graph.Vertex} → BasePath X.graph v w →
    X.Chain X.graph.Edge v
  | _, _, .edge e => Finsupp.single ⟨_, _, e, arr (.refl _)⟩ 1
  | _, _, .refl _ => 0
  | _, _, .symm p => - shift (arr p.symm) (edges p)
  | _, _, .trans p q => edges p + shift (arr p) (edges q)

/-- The groupoid laws do not change the count of edges.  The cells do. -/
theorem edges_law {p q : BasePath X.graph v w} (h : BaseEq p q) :
    edges (X := X) p = edges q := by
  induction h with
  | rfl => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr h ih => simp only [edges, ih, arr_law (X := X) (.symm_congr h)]
  | trans_congr h _ ih ih' => simp only [edges, ih, ih', arr_law (X := X) h]
  | assoc p q r => simp only [edges, map_add, shift_arr_trans, add_assoc]
  | refl_trans p => simp only [edges, shift_refl, zero_add]
  | trans_refl p => simp only [edges, map_zero, add_zero]
  | trans_symm p =>
      simp only [edges, map_neg, shift_arr_trans]
      rw [shift_eq_self (.trans_symm p), add_neg_cancel]
  | symm_trans p => simp only [edges, neg_add_cancel]

/-! ## Counting cells -/

/-- How often a derivation uses each cell at each place. -/
noncomputable def uses : {v w : X.graph.Vertex} → {p q : BasePath X.graph v w} →
    Deriv X p q → X.Chain X.Cell v
  | _, _, _, _, .law _ => 0
  | _, _, _, _, .cell c => Finsupp.single ⟨_, _, c, arr (.refl _)⟩ 1
  | _, _, _, _, .symm d => - uses d
  | _, _, _, _, .trans d e => uses d + uses e
  | _, _, _, _, .hcomp (p := p) d e => uses d + shift (arr p) (uses e)
  | _, _, _, _, .inv (p := p) d => - shift (arr p.symm) (uses d)

/-- **Equal derivations use the same cells at the same places.** -/
theorem DerivEq.uses_eq {p q : BasePath X.graph v w} {d e : Deriv X p q} (h : DerivEq d e) :
    uses d = uses e := by
  induction h with
  | rfl => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [uses, ih]
  | trans_congr _ _ ih ih' => simp only [uses, ih, ih']
  | hcomp_congr _ _ ih ih' => simp only [uses, ih, ih']
  | inv_congr _ ih => simp only [uses, ih]
  | assoc d e f => simp only [uses, add_assoc]
  | interchange d e d' e' =>
      simp only [uses, map_add, d.arr_eq]
      abel
  | nat_assoc d e f => simp only [uses, map_add, shift_arr_trans, add_assoc, add_zero, zero_add]
  | nat_trans_symm d =>
      simp only [uses, map_neg, shift_arr_trans]
      rw [shift_eq_self (.trans_symm _), add_neg_cancel, add_zero]
  | nat_symm_trans d => simp only [uses, neg_add_cancel, add_zero]
  | _ => simp [uses]

/-- The boundary of a cell at the place where it starts. -/
noncomputable def cellBoundary (c : X.Cell v w) : X.Chain X.graph.Edge v :=
  edges (X.left c) - edges (X.right c)

/-- The boundary of a count of cells. -/
noncomputable def boundary : X.Chain X.Cell v →+ X.Chain X.graph.Edge v :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _) (shift s.arrow (cellBoundary s.item))

@[simp] theorem boundary_single (s : X.At X.Cell v) (n : ℤ) :
    boundary (Finsupp.single s n) = n • shift s.arrow (cellBoundary s.item) := by
  simp [boundary]

theorem boundary_shift (g : X.Arrow u v) (c : X.Chain X.Cell v) :
    boundary (shift g c) = shift g (boundary c) := by
  refine DFunLike.congr_fun (f := boundary.comp (shift g)) (g := (shift g).comp boundary)
    (Finsupp.addHom_ext fun s n => ?_) c
  simp [At.move, shift_shift]

/-- **The boundary of the count of a derivation** is the difference of its two paths. -/
theorem boundary_uses {p q : BasePath X.graph v w} (d : Deriv X p q) :
    boundary (uses d) = edges p - edges q := by
  induction d with
  | law h => simp [uses, edges_law h]
  | cell c => simp [uses, cellBoundary]
  | symm d ih => simp [uses, ih]
  | trans d e ih ih' => simp [uses, ih, ih']
  | hcomp d e ih ih' =>
      simp only [uses, map_add, boundary_shift, ih, ih', edges, map_sub, d.arr_eq]
      abel
  | inv d ih =>
      simp only [uses, map_neg, boundary_shift, ih, edges, map_sub, d.inv.arr_eq]
      abel

/-! ## Vertices

The boundary of a count of edges is a count of arrows out of `v`, that is, of vertices of the
universal cover. -/

/-- The boundary of a count of edges. -/
noncomputable def ends : X.Chain X.graph.Edge v →+ ((Σ w, X.Arrow v w) →₀ ℤ) :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _)
    (Finsupp.single ⟨_, s.arrow⟩ 1 - Finsupp.single ⟨_, s.arrow.trans (arr (.edge s.item))⟩ 1)

/-- A base path leads from its start to its end, also when it is seen from another vertex. -/
theorem ends_shift_edges (g : BasePath X.graph u v) (p : BasePath X.graph v w) :
    ends (shift (arr g) (edges p)) =
      Finsupp.single ⟨_, arr g⟩ 1 - Finsupp.single (⟨_, arr (g.trans p)⟩ : Σ w, X.Arrow u w) 1 := by
  induction p generalizing u with
  | edge e =>
      simp only [edges, shift_single, ends, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
        one_zsmul, At.move]
      have h : (arr g).trans (arr (.refl _)) = (arr g : X.Arrow _ _) := arr_law (.trans_refl g)
      rw [h]; rfl
  | refl v =>
      rw [arr_law (X := X) (.trans_refl g)]; simp [edges]
  | symm p ih =>
      simp only [edges, map_neg, shift_arr_trans, ih]
      rw [arr_law (X := X) (p := (g.trans p.symm).trans p) (q := g)]
      · abel
      · exact .tr (.assoc _ _ _) (.tr (.trans_congr (.rfl _) (.symm_trans _)) (.trans_refl _))
  | trans p q ih ih' =>
      simp only [edges, map_add, shift_arr_trans, ih, ih']
      rw [arr_law (X := X) (.assoc g p q)]
      abel

theorem ends_edges (p : BasePath X.graph v w) :
    ends (edges p) =
      Finsupp.single ⟨_, arr (.refl v)⟩ 1 - Finsupp.single (⟨_, arr p⟩ : Σ w, X.Arrow v w) 1 := by
  have := ends_shift_edges (X := X) (.refl v) p
  rwa [shift_refl, arr_law (X := X) (.refl_trans p)] at this

theorem ends_boundary (c : X.Chain X.Cell v) : ends (boundary c) = 0 := by
  refine DFunLike.congr_fun (f := ends.comp boundary) (g := 0) (Finsupp.addHom_ext fun s n => ?_) c
  obtain ⟨a, b, c, g⟩ := s
  induction g using Quotient.ind with | _ g =>
  have h : arr (X.left c) = arr (X.right c) := (Deriv.cell c).arr_eq
  have h' : arr (g.trans (X.left c)) = arr (g.trans (X.right c)) :=
    ((Deriv.law (.rfl g)).hcomp (.cell c)).arr_eq
  have e₁ := ends_shift_edges (X := X) g (X.left c)
  have e₂ := ends_shift_edges (X := X) g (X.right c)
  rw [h'] at e₁
  simp only [AddMonoidHom.comp_apply, boundary_single, map_zsmul, cellBoundary, map_sub]
  have : ends (shift (arr g) (edges (X.left c))) = ends (shift (arr g) (edges (X.right c))) :=
    e₁.trans e₂.symm
  change n • (ends (shift (arr g) (edges (X.left c))) -
    ends (shift (arr g) (edges (X.right c)))) = 0
  rw [this, sub_self, zsmul_zero]

/-- If the difference of two base paths is a boundary, then they are the same arrow. -/
theorem arr_eq_of_boundary {p q : BasePath X.graph v w} {c : X.Chain X.Cell v}
    (h : boundary c = edges p - edges q) : arr p = arr q := by
  have e := ends_boundary c
  rw [h, map_sub, ends_edges, ends_edges, sub_sub_sub_cancel_left, sub_eq_zero] at e
  have := (Finsupp.single_left_inj one_ne_zero).1 e
  exact (eq_of_heq (Sigma.mk.inj this).2).symm

end TwoComplex

end ComputationalPaths
