/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Realise
import ComputationalPaths.Path.TypeTheory.TypedPath.PresentedFull

/-!
# Path terms between open terms

What are the path terms `a ⟶ b` when `a` and `b` have free variables?  Up to
equality in the calculus, they are the normal terms whose constants are arrows of
the presented groupoid instead of vertices.  The sources of the arrows give the
normal form of `a`, and the targets give the normal form of `b`.  A path is thus
one arrow for every occurrence of a vertex in the normal form of `a`, and nothing
for the variables.  "Normal" means fixed by `Tm.nf`, which picks one term from
each conversion class (`Tm.conv_iff_nf`).

* `openEquiv`: the bijection between path terms `a ⟶ b` up to `PathEqR` and those
  arrow terms, for every context, every type and every presented groupoid.
  `openEquiv_trans` says that it respects composition.
* `read_eq_iff`: two path terms are equal exactly when they have the same reading.
* `real_sim_iff`: the same without choosing normal forms.  Two arrow terms give
  the same path exactly when they are convertible.

Three consequences:

* `embedR_full_open`: between two *vertices* the closed theorem holds in every
  context.  Every path term equals an embedded base path, unique in the presented
  groupoid.
* `PathTm.comp_of_vertexFree`: every path from a point without vertices, such as a
  variable, equals a computation up to `PathEqR`, and so every loop there equals
  reflexivity.
* `apply_variable_full`: for a variable `f : base → base`, the paths from `f v` to
  `f w` are the paths `f e` with `e` a base path from `v` to `w`.

The closed theorem does not hold for all open points of base type.  Every closed
point of base type computes to a vertex, and every closed path there is an
embedded base path between computations.  `variable_not_vertex` and
`apply_variable_not_embedded` are the counterexamples: a variable applied to a
vertex computes to no vertex, so none of its paths has that form.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {R : Relations G} {Γ Δ : Ctx} {A B : Ty}

open ArrowTm

/-! ## The classification -/

/-- **Two path terms are equal exactly when they have the same reading**, in
every context and at every type. -/
theorem read_eq_iff {a b : Tm G Γ A} {p q : PathTm a b} :
    PathEqR R p q ↔ p.read R = q.read R := by
  refine ⟨read_sound, fun h => Sim.to_eq ((sim_read p).trans ?_)⟩
  rw [h]
  exact (sim_read q).symm

/-- Every normal arrow term with the right ends is the reading of a path term. -/
theorem exists_read {a b : Tm G Γ A} (t : ArrowTm R Γ A) (hn : t.nf = t) (hd : dom t = a.nf)
    (hc : cod t = b.nf) : ∃ p : PathTm a b, p.read R = t := by
  obtain ⟨c⟩ : Conv a (dom t) := hd ▸ a.conv_nf
  obtain ⟨c'⟩ : Conv (cod t) b := hc ▸ b.conv_nf.symm
  exact ⟨.conj c.1 (real t) c'.1, ((real t).read_conj c c').trans ((read_real t).trans hn)⟩

/-- Path terms with convertible ends are equal, up to computations at the ends,
exactly when they have the same reading. -/
theorem sim_iff_read {a b a' b' : Tm G Γ A} {p : PathTm a b} {q : PathTm a' b'} :
    Sim R p q ↔ p.read R = q.read R := by
  refine ⟨read_sim, fun h => (sim_read p).trans ?_⟩
  rw [h]
  exact (sim_read q).symm

/-- Two arrow terms give the same path exactly when they are convertible.  This
does not depend on the choice of normal forms. -/
theorem real_sim_iff {t u : ArrowTm R Γ A} : Sim R (real t) (real u) ↔ Conv t u := by
  rw [sim_iff_read, read_real, read_real, Tm.conv_iff_nf]

variable (R) in
/-- Path terms from `a` to `b`, up to equality over the presented groupoid. -/
def OpenClass (a b : Tm G Γ A) : Type u :=
  Quotient (α := PathTm a b) ⟨PathEqR R, fun p => .rfl p, .sym, .tr⟩

namespace OpenClass

/-- The class of a path term. -/
def mk {a b : Tm G Γ A} (p : PathTm a b) : OpenClass R a b := Quotient.mk _ p

/-- Composition of classes. -/
def trans {a b c : Tm G Γ A} : OpenClass R a b → OpenClass R b c → OpenClass R a c :=
  Quotient.lift₂ (fun p q => .mk (p.trans q))
    fun _ _ _ _ h h' => Quotient.sound (.trans_congr h h')

end OpenClass

variable (R) in
/-- Normal terms over the arrows of the presented groupoid whose sources form the
normal form of `a` and whose targets form the normal form of `b`. -/
def NormalArrow (a b : Tm G Γ A) : Type u :=
  { t : ArrowTm R Γ A // t.nf = t ∧ dom t = a.nf ∧ cod t = b.nf }

/-- The reading of a class. -/
noncomputable def OpenClass.read {a b : Tm G Γ A} : OpenClass R a b → NormalArrow R a b :=
  Quotient.lift (fun p => ⟨p.read R, p.read_nf, p.read_dom, p.read_cod⟩)
    fun _ _ h => Subtype.ext (read_sound h)

theorem OpenClass.read_injective {a b : Tm G Γ A} {p q : OpenClass R a b}
    (h : p.read = q.read) : p = q := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound (read_eq_iff.2 (congrArg Subtype.val h))

theorem OpenClass.read_surjective {a b : Tm G Γ A} (t : NormalArrow R a b) :
    ∃ p : OpenClass R a b, p.read = t :=
  let ⟨p, h⟩ := exists_read t.1 t.2.1 t.2.2.1 t.2.2.2
  ⟨.mk p, Subtype.ext h⟩

/-- **Path terms between open terms.**  In every context `Γ` and at every type
`A`, the path terms from `a` to `b` up to `PathEqR R` are the normal terms over
the arrows of the presented groupoid whose sources form the normal form of `a` and
whose targets form the normal form of `b`. -/
noncomputable def openEquiv (R : Relations G) (a b : Tm G Γ A) :
    Path.SimpleEquiv (OpenClass R a b) (NormalArrow R a b) where
  toFun := OpenClass.read
  invFun t := (OpenClass.read_surjective t).choose
  left_inv p := OpenClass.read_injective (OpenClass.read_surjective p.read).choose_spec
  right_inv t := (OpenClass.read_surjective t).choose_spec

/-- The equivalence respects composition: arrow terms are composed arrow by
arrow. -/
theorem openEquiv_trans {a b c : Tm G Γ A} (p : OpenClass R a b) (q : OpenClass R b c) :
    ((openEquiv R a c).toFun (p.trans q)).1 =
      mul ((openEquiv R a b).toFun p).1 ((openEquiv R b c).toFun q).1 := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  rfl

/-- With no relations this classifies path terms up to `PathEq`. -/
theorem read_eq_iff_none {a b : Tm G Γ A} {p q : PathTm a b} :
    PathEq p q ↔ p.read (.none G) = q.read (.none G) :=
  pathEqR_none.symm.trans read_eq_iff

/-! ## Between vertices -/

theorem Tm.eq_var_of_map {C : Type u} {φ : C → G.Vertex} {t : Tm (consts C) Γ A} {x : Var Γ A}
    (h : t.map (H := G) φ = .var x) : t = .var x := by
  cases t <;> simp only [map, reduceCtorEq, var.injEq] at h
  rw [h]

theorem Tm.eq_vertex_of_map {C : Type u} {φ : C → G.Vertex} {t : Tm (consts C) Γ .base}
    {v : G.Vertex} (h : t.map (H := G) φ = .vertex v) : ∃ c, t = .vertex c ∧ φ c = v := by
  cases t <;> simp only [map, reduceCtorEq, vertex.injEq] at h
  exact ⟨_, rfl, h⟩

theorem Tm.eq_app_of_map {C : Type u} {φ : C → G.Vertex} {t : Tm (consts C) Γ B}
    {f : Tm G Γ (.arr A B)} {a : Tm G Γ A} (h : t.map (H := G) φ = .app f a) :
    ∃ g s, t = .app g s ∧ g.map (H := G) φ = f ∧ s.map (H := G) φ = a := by
  cases t <;> simp only [map, reduceCtorEq, app.injEq] at h
  obtain ⟨rfl, h, h'⟩ := h
  exact ⟨_, _, rfl, eq_of_heq h, eq_of_heq h'⟩

/-- **No new paths between vertices, in any context.**  Free variables do not add
path terms between two vertices. -/
theorem embedR_full_open (R : Relations G) {v w : G.Vertex}
    (p : PathTm (G := G) (Γ := Γ) (.vertex v) (.vertex w)) :
    ∃ e : BasePath G v w, PathEqR R p (embed e) := by
  have hd : dom (p.read R) = .vertex v := p.read_dom
  have hc : cod (p.read R) = .vertex w := p.read_cod
  obtain ⟨⟨v', w', c⟩, ht, rfl⟩ := Tm.eq_vertex_of_map hd
  rw [ht] at hc
  injection hc with _ hc
  obtain rfl : w' = w := hc
  refine ⟨c.out, read_eq_iff.2 (ht.trans ?_)⟩
  rw [read_embed, c.mk_out]

/-- The base path is unique in the presented groupoid. -/
theorem embedR_full_open_unique {v w : G.Vertex}
    {p : PathTm (G := G) (Γ := Γ) (.vertex v) (.vertex w)} {e e' : BasePath G v w}
    (h : PathEqR R p (embed e)) (h' : PathEqR R p (embed e')) : BaseEqR R e e' :=
  embedR_faithful (h.sym.tr h')

/-- The case of a graph: `embed_full` without the restriction to closed terms. -/
theorem embed_full_open {v w : G.Vertex}
    (p : PathTm (G := G) (Γ := Γ) (.vertex v) (.vertex w)) :
    ∃ e : BasePath G v w, PathEq p (embed e) :=
  let ⟨e, he⟩ := embedR_full_open (.none G) p
  ⟨e, pathEqR_none.1 he⟩

/-! ## Points without vertices -/

/-- No vertex occurs in the term. -/
def Tm.VertexFree : {Γ : Ctx} → {A : Ty} → Tm G Γ A → Prop
  | _, _, .var _ => True
  | _, _, .vertex _ => False
  | _, _, .pair a b => a.VertexFree ∧ b.VertexFree
  | _, _, .fst a => a.VertexFree
  | _, _, .snd a => a.VertexFree
  | _, _, .lam b => b.VertexFree
  | _, _, .app f a => f.VertexFree ∧ a.VertexFree

/-- A term without vertices comes from a term without constants. -/
theorem Tm.VertexFree.lift {a : Tm G Γ A} (h : a.VertexFree) :
    ∃ a₀ : Tm (consts PEmpty.{u + 1}) Γ A, a₀.map (H := G) PEmpty.elim = a := by
  induction a with
  | var x => exact ⟨.var x, rfl⟩
  | vertex v => exact h.elim
  | pair a b ih ih' =>
      obtain ⟨x, rfl⟩ := ih h.1
      obtain ⟨y, rfl⟩ := ih' h.2
      exact ⟨.pair x y, rfl⟩
  | fst a ih => obtain ⟨x, rfl⟩ := ih h; exact ⟨.fst x, rfl⟩
  | snd a ih => obtain ⟨x, rfl⟩ := ih h; exact ⟨.snd x, rfl⟩
  | lam a ih => obtain ⟨x, rfl⟩ := ih h; exact ⟨.lam x, rfl⟩
  | app a b ih ih' =>
      obtain ⟨x, rfl⟩ := ih h.1
      obtain ⟨y, rfl⟩ := ih' h.2
      exact ⟨.app x y, rfl⟩

/-- **Every path from a point without vertices equals a computation**, up to
`PathEqR`.  The path term itself may contain edges. -/
theorem PathTm.comp_of_vertexFree {a b : Tm G Γ A} (h : a.VertexFree) (p : PathTm a b) :
    ∃ c : Comp a b, PathEqR R p c.1 := by
  obtain ⟨a₀, rfl⟩ := h.lift
  have e : dom (p.read R) = a₀.nf.map (H := G) PEmpty.elim := p.read_dom.trans (Tm.nf_map _ _)
  obtain ⟨z, hz, hz'⟩ := Tm.zip (G := consts R.Arrow) (H := consts PEmpty.{u + 1}) _ _ _ _ e
  have key : p.read R = a₀.nf.map (H := consts R.Arrow) PEmpty.elim := by
    rw [← hz, ← hz', Tm.map_map]
    exact Tm.map_congr (H := consts R.Arrow) (fun x : Agree _ PEmpty.elim => (Agree.snd x).elim) z
  have hb : (a₀.map (H := G) PEmpty.elim).nf = b.nf := by
    rw [← p.read_cod (R := R), ← p.read_dom (R := R), key]
    refine (Tm.map_map _ _ _).trans (Eq.trans ?_ (Tm.map_map _ _ _).symm)
    exact Tm.map_congr (fun x : PEmpty.{u + 1} => x.elim) _
  obtain ⟨c⟩ := Tm.conv_iff_nf.2 hb
  refine ⟨c, read_eq_iff.2 (key.trans ?_)⟩
  rw [c.1.read_comp c.2]
  refine Eq.trans ?_ (Tm.nf_map _ _).symm
  rw [Tm.nf_map]
  refine Eq.trans ?_ (Tm.map_map _ _ _).symm
  exact Tm.map_congr (fun x : PEmpty.{u + 1} => x.elim) _

/-- Every loop at a point without vertices equals reflexivity up to `PathEqR`. -/
theorem PathTm.loop_of_vertexFree {a : Tm G Γ A} (h : a.VertexFree) (p : PathTm a a) :
    PathEqR R p (.refl a) :=
  let ⟨c, hc⟩ := p.comp_of_vertexFree (R := R) h
  hc.tr (.law (.coherence c (.refl a)))

/-- Every loop at a variable, of any type, equals reflexivity up to `PathEqR`. -/
theorem variable_loop (x : Var Γ A) (p : PathTm (G := G) (.var x) (.var x)) :
    PathEqR R p (.refl _) :=
  p.loop_of_vertexFree (by simp only [Tm.VertexFree])

/-! ## A function variable applied to a vertex -/

section Variable

variable (f : Var Γ (.arr .base .base))

/-- A base path under a function variable. -/
def applyVar {v w : G.Vertex} (e : BasePath G v w) :
    PathTm (G := G) (Γ := Γ) (.app (.var f) (.vertex v)) (.app (.var f) (.vertex w)) :=
  .app (.refl (.var f)) (embed e)

theorem read_applyVar {v w : G.Vertex} (e : BasePath G v w) :
    (applyVar f e).read R = .app (.var f) (.vertex ⟨v, w, .mk e⟩) := by
  simp only [applyVar, PathTm.read]
  rw [read_embed]
  exact Tm.nf_app (G := consts R.Arrow) (.var f) (.vertex ⟨v, w, .mk e⟩)

/-- Every path from `f v` to `f w` applies `f` to a base path from `v` to `w`. -/
theorem apply_variable_full {v w : G.Vertex}
    (p : PathTm (G := G) (Γ := Γ) (.app (.var f) (.vertex v)) (.app (.var f) (.vertex w))) :
    ∃ e : BasePath G v w, PathEqR R p (applyVar f e) := by
  have hd : dom (p.read R) = .app (.var f) (.vertex v) := p.read_dom
  have hc : cod (p.read R) = .app (.var f) (.vertex w) := p.read_cod
  obtain ⟨g, s, ht, hg, hs⟩ := Tm.eq_app_of_map hd
  obtain rfl := Tm.eq_var_of_map hg
  obtain ⟨⟨v', w', c⟩, rfl, rfl⟩ := Tm.eq_vertex_of_map hs
  rw [ht] at hc
  injection hc with _ _ _ _ hc
  injection hc with _ hc
  obtain rfl : w' = w := hc
  refine ⟨c.out, read_eq_iff.2 (ht.trans ?_)⟩
  rw [read_applyVar, c.mk_out]

/-- A function variable keeps base paths apart that differ in the presented
groupoid. -/
theorem applyVar_eq_iff {v w : G.Vertex} {e e' : BasePath G v w} :
    PathEqR R (applyVar f e) (applyVar f e') ↔ BaseEqR R e e' := by
  refine ⟨fun h => ?_, fun h => .app_congr (.rfl _) (embedR_congr h)⟩
  have k := read_sound h
  rw [read_applyVar, read_applyVar] at k
  injection k with _ _ _ _ k
  injection k with _ k
  injection k with _ _ k
  exact Relations.Class.mk_eq_iff.1 k

/-- The same as a library `Path` between arrows of the presented groupoid. -/
noncomputable def applyVarPath {v w : G.Vertex} {e e' : BasePath G v w}
    (h : PathEqR R (applyVar f e) (applyVar f e')) :
    Path (Relations.Class.mk e : R.Class v w) (.mk e') :=
  Path.stepChain (Relations.Class.mk_eq_iff.2 ((applyVar_eq_iff f).1 h))

/-- `closed_base_point` fails in a nonempty context: a function variable applied
to a vertex computes to no vertex. -/
theorem variable_not_vertex (v w : G.Vertex) :
    ¬ Conv (.app (.var f) (.vertex v) : Tm G Γ .base) (.vertex w) := fun h => by
  have e : (Tm.app (.var f) (.vertex v) : Tm G Γ .base) = .vertex w := h.nf_eq
  cases e

/-- The closed description of paths at base type fails in a nonempty context: no
path out of `f v` is an embedded base path between computations. -/
theorem apply_variable_not_embedded {v : G.Vertex} {b : Tm G Γ .base}
    (p : PathTm (.app (.var f) (.vertex v)) b) :
    ¬ ∃ (x y : G.Vertex) (h : Comp (.app (.var f) (.vertex v)) (.vertex x))
      (h' : Comp (.vertex y) b) (e : BasePath G x y), PathEqR R p (.conj h.1 (embed e) h'.1) :=
  fun ⟨_, _, h, _⟩ => variable_not_vertex f v _ ⟨h⟩

/-- On the circle, applying a function variable to the loop gives a loop at an
open point that is not reflexivity. -/
theorem applyVar_circleLoop :
    ¬ PathEq (applyVar f circleLoop) (.refl (.app (.var f) (.vertex (G := circle) ()))) := by
  intro h
  have k : PathEq (applyVar f circleLoop) (applyVar f (.refl (G := circle) ())) :=
    h.tr (PathEq.app_refl (.var f) (.vertex (G := circle) ())).sym
  have := winding_eq (baseEqR_none.1 ((applyVar_eq_iff f).1 (pathEqR_none.2 k)))
  simp [winding, circleLoop] at this

end Variable

end ComputationalPaths.TypedPath
