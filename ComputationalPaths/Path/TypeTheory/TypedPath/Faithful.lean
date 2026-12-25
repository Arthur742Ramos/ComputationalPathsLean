/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Presented
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Distinct loops stay distinct

`embed_eq_iff`: two base paths are equal in the typed path calculus exactly when
the groupoid laws alone identify them.  Products, functions, beta, eta and
interchange add no equation between base paths, in any context.

This is `embedR_eq_iff` of `Presented.lean` for the empty set of relations.  The
proof there interprets the calculus in groupoids with the presented groupoid at
the base type, here the free groupoid on `G`, and reads the class of a base path
off its interpretation.

The end of the file has two concrete graphs.  On the circle the `n`-fold loops
are pairwise distinct, while `QuotientPathInduction.rweqAny` identifies the
corresponding raw `Path`s.  On the figure eight the two loops do not commute.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ : Ctx} {A : Ty}

/-! ## The free groupoid -/

/-- `BaseEq` as a setoid. -/
def baseSetoid (G : Graph.{u}) (v w : G.Vertex) : Setoid (BasePath G v w) where
  r := BaseEq
  iseqv := ⟨.rfl, .sym, .tr⟩

/-- Base paths up to the groupoid laws. -/
def BaseClass (G : Graph.{u}) (v w : G.Vertex) : Type u := Quotient (baseSetoid G v w)

/-- The class of a base path. -/
def BasePath.cls {v w : G.Vertex} (p : BasePath G v w) : BaseClass G v w :=
  Quotient.mk (baseSetoid G v w) p

theorem BasePath.cls_eq_iff {v w : G.Vertex} {p q : BasePath G v w} :
    p.cls = q.cls ↔ BaseEq p q :=
  ⟨fun h => Quotient.exact (s := baseSetoid G v w) h,
    fun h => Quotient.sound (s := baseSetoid G v w) h⟩

namespace BaseClass

/-- The inverse of a class. -/
def symm {v w : G.Vertex} : BaseClass G v w → BaseClass G w v :=
  Quotient.lift (fun p => p.symm.cls) fun _ _ h => BasePath.cls_eq_iff.2 (.symm_congr h)

/-- The composite of two classes. -/
def trans {v w x : G.Vertex} : BaseClass G v w → BaseClass G w x → BaseClass G v x :=
  Quotient.lift₂ (fun p q => (p.trans q).cls)
    fun _ _ _ _ h h' => BasePath.cls_eq_iff.2 (.trans_congr h h')

end BaseClass

/-- The arrows of the free groupoid are the arrows of the groupoid presented by
`G` with no relations. -/
def baseClassEquiv (v w : G.Vertex) :
    Path.SimpleEquiv (BaseClass G v w) ((Relations.none G).Class v w) where
  toFun := Quotient.lift (fun p => .mk p) fun _ _ h => Relations.Class.mk_eq_iff.2 (.law h)
  invFun := Quotient.lift (fun p => p.cls) fun _ _ h => BasePath.cls_eq_iff.2 (baseEqR_none.1 h)
  left_inv p := by
    induction p using Quotient.ind
    rfl
  right_inv p := by
    induction p using Quotient.ind
    rfl

theorem baseClassEquiv_trans {v w x : G.Vertex} (p : BaseClass G v w) (q : BaseClass G w x) :
    (baseClassEquiv v x).toFun (p.trans q) =
      ((baseClassEquiv v w).toFun p).trans ((baseClassEquiv w x).toFun q) := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  rfl

/-- The interpretation of `G` in its own free groupoid, the groupoid presented
by `G` with no relations.  Its arrows are classes for `Relations.none G`, and
`baseClassEquiv` translates them to `BaseClass`. -/
abbrev freeInterp (G : Graph.{u}) : Interp G := (Relations.none G).interp

/-- An embedded base path is interpreted by its own class in the free groupoid. -/
theorem freeInterp_embed {v w : G.Vertex} (p : BasePath G v w)
    (γ : ((freeInterp G).ctx Γ).Ob) :
    ((freeInterp G).path (embed p)).app γ =
      (⟨v, w, (baseClassEquiv v w).toFun p.cls⟩ : (Relations.none G).Arrow) :=
  (Relations.none G).path_embed p γ

/-! ## Faithfulness -/

/-- **Distinct loops stay distinct.**  If the typed path calculus identifies two
base paths, in any context, then the groupoid laws already do. -/
theorem embed_faithful {v w : G.Vertex} {p q : BasePath G v w}
    (h : PathEq (embed (Γ := Γ) p) (embed q)) : BaseEq p q :=
  baseEqR_none.1 (embedR_faithful (pathEqR_none.2 h))

/-- Conservativity: on base paths the calculus proves the groupoid laws and
nothing more. -/
theorem embed_eq_iff {v w : G.Vertex} {p q : BasePath G v w} :
    PathEq (embed (Γ := Γ) p) (embed q) ↔ BaseEq p q :=
  ⟨embed_faithful, embed_congr⟩

/-- Distinct vertices are not convertible, so no computation of points joins two
base points. -/
theorem vertex_injective {v w : G.Vertex}
    (h : Conv (.vertex v : Tm G Γ .base) (.vertex w)) : v = w :=
  congrArg (fun F => F.ob fun A _ => (freeInterp G).point v A) ((freeInterp G).tm_conv h)

/-! ## The circle -/

/-- One vertex and one edge. -/
abbrev circle : Graph.{0} := ⟨Unit, fun _ _ => Unit⟩

/-- The generating loop. -/
def circleLoop : BasePath circle () () := .edge ()

/-- The `n`-fold loop. -/
def circlePow : Nat → BasePath circle () ()
  | 0 => .refl (G := circle) ()
  | n + 1 => (circlePow n).trans circleLoop

/-- Signed number of times a base path crosses the edge. -/
def winding : {v w : circle.Vertex} → BasePath circle v w → Int
  | _, _, .edge _ => 1
  | _, _, .refl _ => 0
  | _, _, .symm p => -winding p
  | _, _, .trans p q => winding p + winding q

theorem winding_eq {v w : circle.Vertex} {p q : BasePath circle v w} (h : BaseEq p q) :
    winding p = winding q := by
  induction h with
  | rfl p => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | _ => simp only [winding] <;> omega

theorem winding_circlePow (n : Nat) : winding (circlePow n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [circlePow, circleLoop, winding, ih]; omega

/-- Winding is well defined on typed path terms: equal terms give a `Path`
between the separately computed winding numbers. -/
noncomputable def windingPath {v w : circle.Vertex} {p q : BasePath circle v w}
    (h : PathEq (embed (Γ := Γ) p) (embed q)) : Path (winding p) (winding q) :=
  Path.stepChain (winding_eq (embed_faithful h))

/-- The powers of the loop are pairwise distinct in the typed calculus. -/
theorem circlePow_injective {m n : Nat}
    (h : PathEq (embed (Γ := Γ) (circlePow m)) (embed (circlePow n))) : m = n := by
  have e := (windingPath h).toEq
  rw [winding_circlePow, winding_circlePow] at e
  omega

/-- The typed calculus does not have the collapse of `rweqAny`: some two path
terms with the same endpoints are not equal. -/
theorem not_total : ¬ ∀ p q : PathTm (G := circle) (Γ := Γ) (.vertex ()) (.vertex ()),
    PathEq p q :=
  fun h => absurd (circlePow_injective (h (embed (circlePow 1)) (embed (circlePow 0)))) (by decide)

/-- Read a base path on the circle as a raw library path, one step per edge. -/
noncomputable def rawPath :
    {v w : circle.Vertex} → BasePath circle v w → Path PUnit.unit.{1} PUnit.unit
  | _, _, .edge _ => Path.stepChain rfl
  | _, _, .refl _ => Path.refl _
  | _, _, .symm p => Path.symm (rawPath p)
  | _, _, .trans p q => Path.trans (rawPath p) (rawPath q)

/-- The contrast on one pair of loops: `RwEq` relates the raw readings of the
loop and of reflexivity, and the typed calculus separates them. -/
theorem raw_collapses_typed_separates :
    Nonempty (Path.RwEq (rawPath circleLoop) (rawPath (.refl (G := circle) ()))) ∧
      ¬ PathEq (embed (Γ := Γ) circleLoop) (embed (.refl (G := circle) ())) :=
  ⟨Path.QuotientPathInduction.rweq_total _ _,
    fun h => absurd (winding_eq (embed_faithful h)) (by decide)⟩

/-! ## The figure eight -/

/-- One vertex and two edges. -/
abbrev figureEight : Graph.{0} := ⟨Unit, fun _ _ => Bool⟩

/-- The loop on one side. -/
def side (b : Bool) : BasePath figureEight () () := .edge b

open Path.Rewrite.GroupoidTRS Path.Rewrite.GroupoidConfluence in
/-- Forget to the library's untyped groupoid expressions. -/
def toExpr : {v w : figureEight.Vertex} → BasePath figureEight v w → Expr
  | _, _, .edge b => .atom (if b = true then 1 else 0)
  | _, _, .refl _ => .refl
  | _, _, .symm p => .symm (toExpr p)
  | _, _, .trans p q => .trans (toExpr p) (toExpr q)

open Path.Rewrite.GroupoidTRS Path.Rewrite.GroupoidConfluence in
/-- Equal base paths have the same reduced word. -/
theorem toRW_eq {v w : figureEight.Vertex} {p q : BasePath figureEight v w} (h : BaseEq p q) :
    toRW (toExpr p) = toRW (toExpr q) := by
  induction h with
  | rfl p => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [toExpr, toRW, ih]
  | trans_congr _ _ ih ih' => simp only [toExpr, toRW, ih, ih']
  | assoc p q r => exact toRW_invariant (.trans_assoc _ _ _)
  | refl_trans p => exact toRW_invariant (.trans_refl_left _)
  | trans_refl p => exact toRW_invariant (.trans_refl_right _)
  | trans_symm p => exact toRW_invariant (.trans_symm _)
  | symm_trans p => exact toRW_invariant (.symm_trans _)

/-- The two loops of the figure eight do not commute in the typed calculus, so
interchange for products and functions does not make loops commute. -/
theorem figureEight_noncommuting :
    ¬ PathEq (embed (Γ := Γ) ((side true).trans (side false)))
      (embed ((side false).trans (side true))) :=
  fun h => absurd (toRW_eq (embed_faithful h)) (by decide)

end ComputationalPaths.TypedPath
