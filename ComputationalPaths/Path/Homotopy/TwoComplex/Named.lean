/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Exact
import Mathlib.Data.Finsupp.SMul

/-!
# Naming the cells of a 2-complex

A 2-complex may have different cells with the same sides.  A set of relations cannot tell them
apart.  But a cell can be given a name in the complex itself.  `X.named` has one more edge `name c`
for each cell `c` of `X`, and two cells in place of `c`: one from the left side of `c` to `name c`,
and one from `name c` to the right side.  In topological terms each cell is cut in two along a new
edge.

* `named_apart`: no two cells of `X.named` have the same sides.
* `Deriv.toNamed`: a derivation over `X`, with each cell replaced by its two halves.
* `namedEquiv`: this is a bijection from the derivations over `X` between two base paths of `X`, up
  to equality, to those over `X.named`.  So `X.named` has the same second homotopy groups
  (`piTwoNamed`).
* `toNamed_eq_iff`: it has the same arrows between the vertices too.
* `spheresPiTwo`: an example with many cells that have the same sides.

The proof counts cells at places.  The edge `name c` has to cancel in the boundary of a derivation
between paths of `X`.  So the derivation uses the two halves of `c` equally often at each place.
-/

namespace ComputationalPaths

open TypedPath

universe u

namespace TwoComplex

variable (X : TwoComplex.{u})

/-- The graph of `X` with one more edge for each cell, the name of the cell. -/
abbrev namedGraph : Graph.{u} where
  Vertex := X.graph.Vertex
  Edge v w := X.graph.Edge v w ⊕ X.Cell v w

variable {X}

/-- A base path of `X` as a path in the graph with names. -/
def toNamed : {v w : X.graph.Vertex} → BasePath X.graph v w → BasePath X.namedGraph v w
  | _, _, .edge e => .edge (.inl e)
  | _, _, .refl v => .refl (G := X.namedGraph) v
  | _, _, .symm p => .symm (toNamed p)
  | _, _, .trans p q => .trans (toNamed p) (toNamed q)

/-- Read the name of a cell as its left side. -/
def ofNamed : {v w : X.graph.Vertex} → BasePath X.namedGraph v w → BasePath X.graph v w
  | _, _, .edge (.inl e) => .edge e
  | _, _, .edge (.inr c) => X.left c
  | _, _, .refl v => .refl (G := X.graph) v
  | _, _, .symm p => .symm (ofNamed p)
  | _, _, .trans p q => .trans (ofNamed p) (ofNamed q)

@[simp] theorem ofNamed_toNamed {v w : X.graph.Vertex} (p : BasePath X.graph v w) :
    ofNamed (toNamed p) = p := by
  induction p with
  | edge _ => rfl
  | refl _ => rfl
  | symm _ ih => exact congrArg BasePath.symm ih
  | trans _ _ ih ih' => exact congr (congrArg BasePath.trans ih) ih'

variable (X) in
/-- The complex with a name for each cell.  A cell of `X` is cut in two along its name. -/
abbrev named : TwoComplex.{u} where
  graph := X.namedGraph
  Cell v w := X.Cell v w ⊕ X.Cell v w
  left := Sum.elim (fun c => toNamed (X.left c)) fun c => .edge (.inr c)
  right := Sum.elim (fun c => .edge (.inr c)) fun c => toNamed (X.right c)

/-- A path of `X` is not the name of a cell. -/
theorem toNamed_ne {v w : X.graph.Vertex} (p : BasePath X.graph v w) (c : X.Cell v w) :
    toNamed p ≠ .edge (.inr c) := by
  cases p with
  | edge e => exact fun h => Sum.inl_ne_inr (BasePath.edge.inj h)
  | refl _ => exact fun h => nomatch h
  | symm _ => exact fun h => nomatch h
  | trans _ _ => exact fun h => nomatch h

/-- **No two cells of the complex with names have the same sides.** -/
theorem named_apart ⦃a b : X.named.graph.Vertex⦄ (c c' : X.named.Cell a b)
    (h : X.named.left c = X.named.left c') (h' : X.named.right c = X.named.right c') : c = c' := by
  rcases c with c | c <;> rcases c' with c' | c'
  · exact congrArg Sum.inl (Sum.inr.inj (BasePath.edge.inj h'))
  · exact absurd h (toNamed_ne _ _)
  · exact absurd h.symm (toNamed_ne _ _)
  · exact congrArg Sum.inr (Sum.inr.inj (BasePath.edge.inj h))

variable {v w : X.graph.Vertex}

theorem toNamed_law {p q : BasePath X.graph v w} (h : BaseEq p q) :
    BaseEq (toNamed p) (toNamed q) := by
  induction h with
  | rfl => exact .rfl _
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | assoc => exact .assoc _ _ _
  | refl_trans => exact .refl_trans _
  | trans_refl => exact .trans_refl _
  | trans_symm => exact .trans_symm _
  | symm_trans => exact .symm_trans _

theorem ofNamed_law {v w : X.namedGraph.Vertex} {p q : BasePath X.namedGraph v w} (h : BaseEq p q) :
    BaseEq (ofNamed p) (ofNamed q) := by
  induction h with
  | rfl => exact .rfl _
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | assoc => exact .assoc _ _ _
  | refl_trans => exact .refl_trans _
  | trans_refl => exact .trans_refl _
  | trans_symm => exact .trans_symm _
  | symm_trans => exact .symm_trans _

/-- A derivation over `X` as one over the complex with names: each cell is replaced by its two
halves. -/
def Deriv.toNamed : {v w : X.graph.Vertex} → {p q : BasePath X.graph v w} → Deriv X p q →
    Deriv X.named (TwoComplex.toNamed p) (TwoComplex.toNamed q)
  | _, _, _, _, .law h => .law (toNamed_law h)
  | _, _, _, _, .cell c => .trans (.cell (X := X.named) (.inl c)) (.cell (X := X.named) (.inr c))
  | _, _, _, _, .symm d => .symm d.toNamed
  | _, _, _, _, .trans d e => .trans d.toNamed e.toNamed
  | _, _, _, _, .hcomp d e => .hcomp d.toNamed e.toNamed
  | _, _, _, _, .inv d => .inv d.toNamed

/-- A derivation over the complex with names, read over `X`: the first half of a cell is trivial. -/
def Deriv.ofNamed : {v w : X.namedGraph.Vertex} → {p q : BasePath X.namedGraph v w} →
    Deriv X.named p q → Deriv X (TwoComplex.ofNamed p) (TwoComplex.ofNamed q)
  | _, _, _, _, .law h => .law (ofNamed_law h)
  | _, _, _, _, .cell (Sum.inl c) => .law (ofNamed_toNamed (X.left c) ▸ .rfl _)
  | _, _, _, _, .cell (Sum.inr c) =>
      .trans (.cell c) (.law ((ofNamed_toNamed (X.right c)).symm ▸ .rfl _))
  | _, _, _, _, .symm d => .symm d.ofNamed
  | _, _, _, _, .trans d e => .trans d.ofNamed e.ofNamed
  | _, _, _, _, .hcomp d e => .hcomp d.ofNamed e.ofNamed
  | _, _, _, _, .inv d => .inv d.ofNamed

/-! ## Arrows -/

/-- An arrow of `X` as an arrow of the complex with names. -/
def Arrow.toNamed : X.Arrow v w → X.named.Arrow v w :=
  Quotient.lift (fun p => arr (X := X.named) (TwoComplex.toNamed p)) fun _ _ h =>
    (nonempty_deriv_iff.2 h).elim fun d => d.toNamed.arr_eq

/-- An arrow of the complex with names as an arrow of `X`. -/
def Arrow.ofNamed : X.named.Arrow v w → X.Arrow v w :=
  Quotient.lift (fun p => arr (X := X) (TwoComplex.ofNamed p)) fun _ _ h =>
    (nonempty_deriv_iff.2 h).elim fun d => d.ofNamed.arr_eq

@[simp] theorem Arrow.ofNamed_toNamed (g : X.Arrow v w) : g.toNamed.ofNamed = g := by
  induction g using Quotient.ind with | _ p =>
  exact congrArg (arr (X := X)) (TwoComplex.ofNamed_toNamed p)

@[simp] theorem Arrow.toNamed_ofNamed {v w : X.namedGraph.Vertex} (g : X.named.Arrow v w) :
    g.ofNamed.toNamed = g := by
  induction g using Quotient.ind with | _ p =>
  change BasePath X.namedGraph v w at p
  refine (arr_eq_iff (X := X.named)).2 ?_
  induction p with
  | edge e =>
      rcases e with e | c
      · exact .law (.rfl _)
      · exact .rel ⟨.inl c, rfl, rfl⟩
  | refl _ => exact .law (.rfl _)
  | symm _ ih => exact .symm_congr ih
  | trans _ _ ih ih' => exact .trans_congr ih ih'

/-- **The complex with names has the same arrows** between the vertices. -/
theorem toNamed_eq_iff {p q : BasePath X.graph v w} :
    BaseEqR X.named.rel (toNamed p) (toNamed q) ↔ BaseEqR X.rel p q := by
  rw [← arr_eq_iff, ← arr_eq_iff]
  exact ⟨fun h => (Arrow.ofNamed_toNamed (arr p)).symm.trans
    ((congrArg Arrow.ofNamed h).trans (Arrow.ofNamed_toNamed (arr q))),
    fun h => congrArg Arrow.toNamed h⟩

theorem Arrow.toNamed_trans {x : X.graph.Vertex} (g : X.Arrow v w) (h : X.Arrow w x) :
    Arrow.toNamed (Relations.Class.trans g h) = g.toNamed.trans h.toNamed := by
  induction g using Quotient.ind; induction h using Quotient.ind; rfl

theorem Arrow.ofNamed_trans {x : X.graph.Vertex} (g : X.named.Arrow v w) (h : X.named.Arrow w x) :
    Arrow.ofNamed (Relations.Class.trans g h) = g.ofNamed.trans h.ofNamed := by
  induction g using Quotient.ind; induction h using Quotient.ind; rfl

/-! ## Counts -/

/-- Count both halves of a cell for each use of it. -/
noncomputable def halves : X.Chain X.Cell v →+ X.named.Chain X.named.Cell v :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _)
    (Finsupp.single ⟨s.dom, s.cod, .inl s.item, s.arrow.toNamed⟩ 1 +
      Finsupp.single ⟨s.dom, s.cod, .inr s.item, s.arrow.toNamed⟩ 1)

/-- The second half of a cell counts as the cell, the first half as nothing. -/
noncomputable def secondOf : X.named.At X.named.Cell v → X.Chain X.Cell v
  | ⟨_, _, .inl _, _⟩ => 0
  | ⟨a, b, .inr c, g⟩ => Finsupp.single ⟨a, b, c, Arrow.ofNamed g⟩ 1

/-- Count the second halves only. -/
noncomputable def second : X.named.Chain X.named.Cell v →+ X.Chain X.Cell v :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _) (secondOf s)

/-- The name of a cell counts as its first half, other edges as nothing. -/
noncomputable def nameOf : X.named.At X.named.graph.Edge v → X.named.Chain X.named.Cell v
  | ⟨_, _, .inl _, _⟩ => 0
  | ⟨a, b, .inr c, g⟩ => Finsupp.single ⟨a, b, .inl c, g⟩ 1

/-- Count the names of cells only, as uses of the first halves. -/
noncomputable def names : X.named.Chain X.named.graph.Edge v →+ X.named.Chain X.named.Cell v :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _) (nameOf s)

theorem halves_single (s : X.At X.Cell v) (n : ℤ) : halves (Finsupp.single s n) =
    n • (Finsupp.single ⟨s.dom, s.cod, .inl s.item, s.arrow.toNamed⟩ 1 +
      Finsupp.single ⟨s.dom, s.cod, .inr s.item, s.arrow.toNamed⟩ 1) := by
  rw [halves, Finsupp.liftAddHom_apply_single]; rfl

theorem second_single (s : X.named.At X.named.Cell v) (n : ℤ) :
    second (Finsupp.single s n) = n • secondOf s := by
  rw [second, Finsupp.liftAddHom_apply_single]; rfl

theorem names_single (s : X.named.At X.named.graph.Edge v) (n : ℤ) :
    names (Finsupp.single s n) = n • nameOf s := by
  rw [names, Finsupp.liftAddHom_apply_single]; rfl

theorem second_halves (c : X.Chain X.Cell v) : second (halves c) = c := by
  refine DFunLike.congr_fun (f := second.comp halves) (g := AddMonoidHom.id _)
    (Finsupp.addHom_ext fun s n => ?_) c
  rw [AddMonoidHom.comp_apply, halves_single, map_zsmul, map_add, second_single, second_single]
  simp only [secondOf, smul_zero, zero_add, Arrow.ofNamed_toNamed, Finsupp.smul_single_one]
  rfl

theorem halves_shift {u : X.graph.Vertex} (g : X.Arrow u v) (c : X.Chain X.Cell v) :
    halves (shift g c) = shift g.toNamed (halves c) := by
  refine DFunLike.congr_fun (f := halves.comp (shift g)) (g := (shift g.toNamed).comp halves)
    (Finsupp.addHom_ext fun s n => ?_) c
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, shift_single, halves_single, halves_single,
    map_zsmul, map_add, shift_single, shift_single]
  simp only [At.move, Arrow.toNamed_trans]

theorem second_shift {u : X.graph.Vertex} (g : X.named.Arrow u v)
    (c : X.named.Chain X.named.Cell v) : second (shift g c) = shift g.ofNamed (second c) := by
  refine DFunLike.congr_fun (f := second.comp (shift g)) (g := (shift g.ofNamed).comp second)
    (Finsupp.addHom_ext fun s n => ?_) c
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, shift_single, second_single, second_single,
    map_zsmul]
  obtain ⟨a, b, c | c, h⟩ := s
  · simp only [At.move, secondOf, map_zero]
  · simp only [At.move, secondOf, shift_single, Arrow.ofNamed_trans]

theorem names_shift {u : X.graph.Vertex} (g : X.named.Arrow u v)
    (c : X.named.Chain X.named.graph.Edge v) : names (shift g c) = shift g (names c) := by
  refine DFunLike.congr_fun (f := names.comp (shift g)) (g := (shift g).comp names)
    (Finsupp.addHom_ext fun s n => ?_) c
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, shift_single, names_single, names_single,
    map_zsmul]
  obtain ⟨a, b, c | c, h⟩ := s
  · simp only [At.move, nameOf, map_zero]
  · simp only [At.move, nameOf, shift_single]

/-- A path of `X` does not run through names. -/
theorem names_edges (p : BasePath X.graph v w) : names (edges (X := X.named) (toNamed p)) = 0 := by
  induction p with
  | edge e => simp only [toNamed, edges]; rw [names_single]; exact smul_zero _
  | refl _ => simp [toNamed, edges]
  | symm p ih => simp only [toNamed, edges, map_neg]; rw [names_shift, ih, map_zero, neg_zero]
  | trans p q ih ih' =>
      simp only [toNamed, edges, map_add]; rw [names_shift, ih, ih', map_zero, add_zero]

/-- The second halves of a count, made whole, differ from it by the names in its boundary. -/
theorem halves_second (c : X.named.Chain X.named.Cell v) :
    halves (second c) = c + names (boundary c) := by
  refine DFunLike.congr_fun (f := halves.comp second)
    (g := AddMonoidHom.id _ + names.comp boundary) (Finsupp.addHom_ext fun s n => ?_) c
  rw [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, second_single,
    boundary_single, map_zsmul, map_zsmul, names_shift]
  obtain ⟨a, b, c | c, g⟩ := s
  · have e : names (cellBoundary (X := X.named) (Sum.inl c)) =
        - Finsupp.single ⟨a, b, .inl c, arr (.refl _)⟩ 1 := by
      refine (map_sub names _ _).trans ?_
      rw [show names (edges (X := X.named) (X.named.left (Sum.inl c))) = 0 from names_edges _]
      exact (zero_sub _).trans (congrArg Neg.neg ((names_single _ _).trans (one_smul _ _)))
    rw [e, map_neg, shift_single, show At.move g (⟨a, b, .inl c, arr (.refl _)⟩ :
      X.named.At X.named.Cell a) = ⟨a, b, .inl c, g⟩ from congrArg _ (arrow_trans_refl g)]
    simp only [secondOf, map_zero, smul_zero, smul_neg, Finsupp.smul_single_one]
    exact (add_neg_cancel _).symm
  · have e : names (cellBoundary (X := X.named) (Sum.inr c)) =
        Finsupp.single ⟨a, b, .inl c, arr (.refl _)⟩ 1 := by
      refine (map_sub names _ _).trans ?_
      rw [show names (edges (X := X.named) (X.named.right (Sum.inr c))) = 0 from names_edges _]
      exact (sub_zero _).trans ((names_single _ _).trans (one_smul _ _))
    rw [e, shift_single, show At.move g (⟨a, b, .inl c, arr (.refl _)⟩ :
      X.named.At X.named.Cell a) = ⟨a, b, .inl c, g⟩ from congrArg _ (arrow_trans_refl g)]
    simp only [secondOf]
    rw [halves_single, one_smul, smul_add, Arrow.toNamed_ofNamed, Finsupp.smul_single_one,
      Finsupp.smul_single_one, add_comm]; rfl

theorem uses_toNamed {p q : BasePath X.graph v w} (d : Deriv X p q) :
    uses d.toNamed = halves (uses d) := by
  induction d with
  | law _ => simp [Deriv.toNamed, uses]
  | cell c => simp [Deriv.toNamed, uses, halves]; rfl
  | symm _ ih => simp [Deriv.toNamed, uses, ih]
  | trans _ _ ih ih' => simp [Deriv.toNamed, uses, ih, ih']
  | @hcomp _ _ _ p _ _ _ d e ih ih' =>
      simp only [Deriv.toNamed, uses, ih, ih', map_add]
      exact congrArg (HAdd.hAdd (halves (uses d))) (halves_shift (arr p) (uses e)).symm
  | @inv _ _ p _ d ih =>
      simp only [Deriv.toNamed, uses, ih, map_neg]
      exact congrArg Neg.neg (halves_shift (arr p.symm) (uses d)).symm

theorem uses_ofNamed {v w : X.named.graph.Vertex} {p q : BasePath X.named.graph v w}
    (d : Deriv X.named p q) : uses d.ofNamed = second (uses d) := by
  induction d with
  | law _ => simp [Deriv.ofNamed, uses]
  | cell c =>
      rcases c with c | c
      · simp [Deriv.ofNamed, uses, second, secondOf]
      · simp [Deriv.ofNamed, uses, second, secondOf]; rfl
  | symm _ ih => simp [Deriv.ofNamed, uses, ih]
  | trans _ _ ih ih' => simp [Deriv.ofNamed, uses, ih, ih']
  | @hcomp _ _ _ p _ _ _ d e ih ih' =>
      simp only [Deriv.ofNamed, uses, ih, ih', map_add]
      exact congrArg (HAdd.hAdd (second (uses d)))
        (second_shift (arr (X := X.named) p) (uses e)).symm
  | @inv _ _ p _ d ih =>
      simp only [Deriv.ofNamed, uses, ih, map_neg]
      exact congrArg Neg.neg (second_shift (arr (X := X.named) p.symm) (uses d)).symm

/-! ## The bijection -/

/-- A derivation up to equality, over the complex with names. -/
def Hom₂.toNamed {p q : BasePath X.graph v w} :
    Hom₂ X p q → Hom₂ X.named (TwoComplex.toNamed p) (TwoComplex.toNamed q) :=
  Quotient.lift (fun d => .mk d.toNamed) fun _ _ h =>
    Hom₂.mk_eq_iff.2 (derivEq_iff_uses.2 (by rw [uses_toNamed, uses_toNamed, h.uses_eq]))

/-- **Naming the cells does not change the derivations** between paths of `X`. -/
theorem Hom₂.toNamed_bijective {p q : BasePath X.graph v w} :
    Function.Bijective (Hom₂.toNamed (p := p) (q := q)) := by
  constructor
  · intro d e h
    induction d using Hom₂.ind with | _ d =>
    induction e using Hom₂.ind with | _ e =>
    have := (Hom₂.mk_eq_iff.1 h).uses_eq
    rw [uses_toNamed, uses_toNamed] at this
    refine Hom₂.mk_eq_iff.2 (derivEq_iff_uses.2 ?_)
    rw [← second_halves (TwoComplex.uses d), this, second_halves]
  · intro d
    induction d using Hom₂.ind with | _ d =>
    obtain ⟨e, he⟩ : ∃ e : Deriv X p q, TwoComplex.uses e = second (TwoComplex.uses d) := by
      have key : ∀ {p' q' : BasePath X.graph v w} (_ : p' = p) (_ : q' = q) (d' : Deriv X p' q'),
          ∃ e : Deriv X p q, TwoComplex.uses e = TwoComplex.uses d' := by
        rintro _ _ rfl rfl d'; exact ⟨d', rfl⟩
      obtain ⟨e, he⟩ := key (ofNamed_toNamed p) (ofNamed_toNamed q) d.ofNamed
      exact ⟨e, he.trans (uses_ofNamed d)⟩
    refine ⟨Hom₂.mk e, Hom₂.mk_eq_iff.2 (derivEq_iff_uses.2 ?_)⟩
    rw [uses_toNamed, he, halves_second, TwoComplex.boundary_uses, map_sub, names_edges,
      names_edges, sub_zero, add_zero]

/-- The derivations over `X` between two paths of `X` are those over the complex with names. -/
noncomputable def namedEquiv (p q : BasePath X.graph v w) :
    Hom₂ X p q ≃ Hom₂ X.named (toNamed p) (toNamed q) :=
  .ofBijective Hom₂.toNamed Hom₂.toNamed_bijective

/-- **The complex with names has the same second homotopy groups.** -/
noncomputable def piTwoNamed (X : TwoComplex.{u}) (v : X.graph.Vertex) :
    PiTwo X v ≃+ PiTwo X.named v :=
  { namedEquiv (.refl v) (.refl v) with
    map_add' := fun d e => by
      induction d using Hom₂.ind with | _ d =>
      induction e using Hom₂.ind with | _ e => rfl }

/-! ## An example: many cells with the same sides -/

/-- One vertex, no edges, and a cell for each element of `K`.  All cells have the trivial path as
both sides.  In topological terms these are spheres that meet in one point. -/
abbrev spheres (K : Type u) : TwoComplex.{u} where
  graph := { Vertex := PUnit, Edge := fun _ _ => PEmpty }
  Cell _ _ := K
  left {_ _} _ := .refl (G := { Vertex := PUnit, Edge := fun _ _ => PEmpty }) _
  right {_ _} _ := .refl (G := { Vertex := PUnit, Edge := fun _ _ => PEmpty }) _

theorem spheres_baseEq {K : Type u} {v w : (spheres K).graph.Vertex}
    (p : BasePath (spheres K).graph v w) : BaseEq p (.refl (G := (spheres K).graph) v) := by
  induction p with
  | edge e => exact e.elim
  | refl _ => exact .rfl _
  | symm p ih => exact .tr (.symm_congr ih) (.tr (.sym (.trans_refl _)) (.symm_trans _))
  | trans p q ih ih' => exact .tr (.trans_congr ih ih') (.trans_refl _)

/-- The places in `spheres K` are its cells. -/
def spheresAt (K : Type u) : (spheres K).At (spheres K).Cell PUnit.unit ≃ K where
  toFun s := s.item
  invFun k := ⟨PUnit.unit, PUnit.unit, k, arr (.refl (G := (spheres K).graph) _)⟩
  left_inv := by
    rintro ⟨⟨⟩, ⟨⟩, k, g⟩
    induction g using Quotient.ind with | _ p =>
    exact congrArg _ (arr_law (X := spheres K) (spheres_baseEq p)).symm
  right_inv _ := rfl

/-- **The second homotopy group of `spheres K` is the free abelian group on `K`.** -/
noncomputable def spheresPiTwo (K : Type u) :
    PiTwo (spheres K) (PUnit.unit : (spheres K).graph.Vertex) ≃+ (K →₀ ℤ) :=
  (piTwoEquiv (spheres K) PUnit.unit).trans <|
    (AddEquiv.addSubgroupCongr (show (boundary (X := spheres K) (v := PUnit.unit)).ker = ⊤ from
      (AddSubgroup.eq_top_iff' _).2 fun c => by
        refine DFunLike.congr_fun (g := (0 : _ →+ _)) (Finsupp.addHom_ext fun s n => ?_) c
        have : cellBoundary (X := spheres K) s.item = 0 := sub_self _
        exact (boundary_single s n).trans (by rw [this, map_zero, smul_zero]; rfl))).trans <|
    AddSubgroup.topEquiv.trans (Finsupp.domCongr (spheresAt K))

end TwoComplex

end ComputationalPaths
