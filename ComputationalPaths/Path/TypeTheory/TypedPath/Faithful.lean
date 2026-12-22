import ComputationalPaths.Path.TypeTheory.TypedPath.Model
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Distinct loops stay distinct

`embed_eq_iff`: two base paths are equal in the typed path calculus exactly when
the groupoid laws alone identify them.  Products, functions, beta, eta and
interchange add no equation between base paths, in any context.

The proof interprets the calculus in groupoids with the free groupoid on `G` at
the base type, and reads the class of a base path off its interpretation.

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

def symm {v w : G.Vertex} : BaseClass G v w → BaseClass G w v :=
  Quotient.lift (fun p => p.symm.cls) fun _ _ h => BasePath.cls_eq_iff.2 (.symm_congr h)

def trans {v w x : G.Vertex} : BaseClass G v w → BaseClass G w x → BaseClass G v x :=
  Quotient.lift₂ (fun p q => (p.trans q).cls)
    fun _ _ _ _ h h' => BasePath.cls_eq_iff.2 (.trans_congr h h')

end BaseClass

/-- Arrows of the free groupoid. -/
structure FreeArrow (G : Graph.{u}) where
  dom : G.Vertex
  cod : G.Vertex
  cls : BaseClass G dom cod

/-- The free groupoid on a graph. -/
def freeGpd (G : Graph.{u}) : Gpd.{u} where
  Ob := G.Vertex
  Ar := FreeArrow G
  src p := p.dom
  tgt p := p.cod
  one v := ⟨v, v, (BasePath.refl v).cls⟩
  inv p := ⟨_, _, p.cls.symm⟩
  mul p q h := ⟨p.dom, q.cod, p.cls.trans (h ▸ q.cls)⟩
  src_one _ := rfl
  tgt_one _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  one_mul x p h := by
    obtain ⟨v, w, p⟩ := p
    cases h
    induction p using Quotient.ind with | _ p =>
    exact congrArg (FreeArrow.mk _ _) (BasePath.cls_eq_iff.2 (.refl_trans p))
  mul_one p x h := by
    obtain ⟨v, w, p⟩ := p
    cases h
    induction p using Quotient.ind with | _ p =>
    exact congrArg (FreeArrow.mk _ _) (BasePath.cls_eq_iff.2 (.trans_refl p))
  mul_inv p h := by
    obtain ⟨v, w, p⟩ := p
    induction p using Quotient.ind with | _ p =>
    exact congrArg (FreeArrow.mk _ _) (BasePath.cls_eq_iff.2 (.trans_symm p))
  inv_mul p h := by
    obtain ⟨v, w, p⟩ := p
    induction p using Quotient.ind with | _ p =>
    exact congrArg (FreeArrow.mk _ _) (BasePath.cls_eq_iff.2 (.symm_trans p))
  assoc p q r h h' k k' := by
    obtain ⟨v, w, p⟩ := p
    obtain ⟨w', x, q⟩ := q
    obtain ⟨x', y, r⟩ := r
    cases h; cases k
    induction p using Quotient.ind with | _ p =>
    induction q using Quotient.ind with | _ q =>
    induction r using Quotient.ind with | _ r =>
    exact congrArg (FreeArrow.mk _ _) (BasePath.cls_eq_iff.2 (.assoc p q r))

/-- The interpretation of `G` in its own free groupoid. -/
def freeInterp (G : Graph.{u}) : Interp G where
  B := freeGpd G
  vertex v := v
  edge {v w} e := ⟨v, w, (BasePath.edge e).cls⟩
  src_edge _ := rfl
  tgt_edge _ := rfl

/-- Every type of a model has a point as soon as the base has one. -/
def Interp.point (M : Interp G) (x : M.B.Ob) : ∀ A, (M.ty A).Ob
  | .base => x
  | .prod A B => (M.point x A, M.point x B)
  | .arr _ B =>
    { ob := fun _ => M.point x B
      ar := fun _ => (M.ty B).one (M.point x B)
      src_ar := fun _ => (M.ty B).src_one _
      tgt_ar := fun _ => (M.ty B).tgt_one _
      ar_one := fun _ => rfl
      ar_mul := fun _ _ _ => ((M.ty B).one_mul _ _ _).symm }

/-! ## Faithfulness -/

/-- An embedded base path is interpreted by its own class. -/
theorem path_embed {v w : G.Vertex} (p : BasePath G v w) (γ : ((freeInterp G).ctx Γ).Ob) :
    ((freeInterp G).path (embed p)).app γ = ⟨v, w, p.cls⟩ := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg (freeGpd G).inv ih
  | trans p q ih ih' =>
      exact
        Gpd.mul_congr (freeGpd G) ih ih' (by rw [ih, ih']; rfl) rfl

/-- **Distinct loops stay distinct.**  If the typed path calculus identifies two
base paths, in any context, then the groupoid laws already do. -/
theorem embed_faithful {v w : G.Vertex} {p q : BasePath G v w}
    (h : PathEq (embed (Γ := Γ) p) (embed q)) : BaseEq p q := by
  have e := (freeInterp G).sound h fun A _ => (freeInterp G).point v A
  rw [path_embed, path_embed] at e
  injection e with _ _ e
  exact BasePath.cls_eq_iff.1 (eq_of_heq (heq_of_eq e))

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
