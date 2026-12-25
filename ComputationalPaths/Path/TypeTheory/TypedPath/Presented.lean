/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Model

/-!
# Relations between base paths

The base type of the calculus is given by a graph `G`.  Here it is given by a
presentation of a groupoid: the graph `G` of generators, and a family
`R : Relations G` of pairs of parallel base paths that are to be equal.

* `BaseEqR R p q`: equality in the presented groupoid, that is, the smallest
  congruence on base paths that contains the groupoid laws and `R`.
* `PathEqR R p q`: equality in the typed calculus over it, that is, the smallest
  congruence on path terms that contains `PathEq` and, in every context, the
  relations `R` between embedded base paths.

`embedR_eq_iff`: two base paths are equal in the typed calculus exactly when they
are equal in the presented groupoid.  No condition on `R` is needed, and the
context is arbitrary.  `PresentedFull.lean` proves that there are no new paths.

`PathEqR R` takes `PathEq` as one rule.  This is the same calculus as the one
with every rule of `PathEq` listed again next to the relations, because each rule
of `PathEq` is a closed schema, an equivalence rule or a congruence rule, and
`PathEqR` is closed under the last two.

With no relations the two equalities are `BaseEq` and `PathEq`
(`baseEqR_none`, `pathEqR_none`), and `Faithful.lean` obtains the theorem for
graphs as that case.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ : Ctx} {A B : Ty}

/-- Relations on a graph: which parallel base paths are to be equal.  Together
with the graph this presents a groupoid. -/
def Relations (G : Graph.{u}) := ∀ v w : G.Vertex, BasePath G v w → BasePath G v w → Prop

/-- No relations. -/
def Relations.none (G : Graph.{u}) : Relations G := fun _ _ _ _ => False

/-! ## The two equalities -/

/-- Equality of base paths in the groupoid presented by `G` and `R`. -/
inductive BaseEqR (R : Relations G) :
    {v w : G.Vertex} → BasePath G v w → BasePath G v w → Prop where
  | law {v w} {p q : BasePath G v w} : BaseEq p q → BaseEqR R p q
  | rel {v w} {p q : BasePath G v w} : R v w p q → BaseEqR R p q
  | sym {v w} {p q : BasePath G v w} : BaseEqR R p q → BaseEqR R q p
  | tr {v w} {p q r : BasePath G v w} : BaseEqR R p q → BaseEqR R q r → BaseEqR R p r
  | symm_congr {v w} {p q : BasePath G v w} : BaseEqR R p q → BaseEqR R p.symm q.symm
  | trans_congr {v w x} {p p' : BasePath G v w} {q q' : BasePath G w x} :
      BaseEqR R p p' → BaseEqR R q q' → BaseEqR R (p.trans q) (p'.trans q')

/-- Equality of path terms over the base type presented by `G` and `R`. -/
inductive PathEqR (R : Relations G) : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} →
    PathTm a b → PathTm a b → Prop where
  | law {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} : PathEq p q → PathEqR R p q
  | rel {Γ : Ctx} {v w : G.Vertex} {p q : BasePath G v w} :
      R v w p q → PathEqR R (embed (Γ := Γ) p) (embed q)
  | sym {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} : PathEqR R p q → PathEqR R q p
  | tr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q r : PathTm a b} :
      PathEqR R p q → PathEqR R q r → PathEqR R p r
  | symm_congr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} :
      PathEqR R p q → PathEqR R p.symm q.symm
  | trans_congr {Γ : Ctx} {A : Ty} {a b c : Tm G Γ A} {p p' : PathTm a b} {q q' : PathTm b c} :
      PathEqR R p p' → PathEqR R q q' → PathEqR R (p.trans q) (p'.trans q')
  | pair_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B}
      {p p' : PathTm a a'} {q q' : PathTm b b'} :
      PathEqR R p p' → PathEqR R q q' → PathEqR R (p.pair q) (p'.pair q')
  | fst_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} {p p' : PathTm a a'} :
      PathEqR R p p' → PathEqR R p.fst p'.fst
  | snd_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} {p p' : PathTm a a'} :
      PathEqR R p p' → PathEqR R p.snd p'.snd
  | lam_congr {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} {p p' : PathTm b b'} :
      PathEqR R p p' → PathEqR R p.lam p'.lam
  | app_congr {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A}
      {p p' : PathTm f f'} {q q' : PathTm a a'} :
      PathEqR R p p' → PathEqR R q q' → PathEqR R (p.app q) (p'.app q')

theorem baseEqR_none {v w : G.Vertex} {p q : BasePath G v w} :
    BaseEqR (.none G) p q ↔ BaseEq p q := by
  refine ⟨fun h => ?_, .law⟩
  induction h with
  | law h => exact h
  | rel h => exact h.elim
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'

theorem pathEqR_none {a b : Tm G Γ A} {p q : PathTm a b} :
    PathEqR (.none G) p q ↔ PathEq p q := by
  refine ⟨fun h => ?_, .law⟩
  induction h with
  | law h => exact h
  | rel h => exact h.elim
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | pair_congr _ _ ih ih' => exact .pair_congr ih ih'
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | lam_congr _ ih => exact .lam_congr ih
  | app_congr _ _ ih ih' => exact .app_congr ih ih'

/-- The embedding respects equality in the presented groupoid. -/
theorem embedR_congr {R : Relations G} {v w : G.Vertex} {p q : BasePath G v w}
    (h : BaseEqR R p q) : PathEqR R (embed (Γ := Γ) p) (embed q) := by
  induction h with
  | law h => exact .law (embed_congr h)
  | rel h => exact .rel h
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'

/-! ## Soundness -/

namespace Interp

/-- The interpretation validates the relations: related base paths denote the
same arrow. -/
def Satisfies (M : Interp G) (R : Relations G) : Prop :=
  ∀ (Γ : Ctx) (v w : G.Vertex) (p q : BasePath G v w), R v w p q →
    ∀ γ, (M.path (embed (Γ := Γ) p)).app γ = (M.path (embed q)).app γ

/-- **Soundness** for the calculus with relations, in every groupoid that
validates them. -/
theorem soundR (M : Interp G) {R : Relations G} (hR : M.Satisfies R) {a b : Tm G Γ A}
    {p q : PathTm a b} (h : PathEqR R p q) : ∀ γ, (M.path p).app γ = (M.path q).app γ := by
  induction h with
  | law h => exact M.sound h
  | rel h => exact hR _ _ _ _ _ h
  | sym _ ih => exact fun γ => (ih γ).symm
  | tr _ _ ih ih' => exact fun γ => (ih γ).trans (ih' γ)
  | symm_congr _ ih => exact fun γ => congrArg _ (ih γ)
  | trans_congr _ _ ih ih' => exact fun γ => Gpd.mul_congr _ (ih γ) (ih' γ) _ _
  | pair_congr _ _ ih ih' => exact fun γ => Prod.ext (ih γ) (ih' γ)
  | fst_congr _ ih => exact fun γ => congrArg Prod.fst (ih γ)
  | snd_congr _ ih => exact fun γ => congrArg Prod.snd (ih γ)
  | lam_congr _ ih => exact fun γ => Gpd.Arrow.ext' rfl rfl fun x => ih _
  | app_congr _ _ ih ih' => exact fun γ => congr2 appAr (ih γ) (ih' γ)

/-- Every type of a model has a point as soon as the base has one. -/
def point (M : Interp G) (x : M.B.Ob) : ∀ A, (M.ty A).Ob
  | .base => x
  | .prod A B => (M.point x A, M.point x B)
  | .arr _ B =>
    { ob := fun _ => M.point x B
      ar := fun _ => (M.ty B).one (M.point x B)
      src_ar := fun _ => (M.ty B).src_one _
      tgt_ar := fun _ => (M.ty B).tgt_one _
      ar_one := fun _ => rfl
      ar_mul := fun _ _ _ => ((M.ty B).one_mul _ _ _).symm }

end Interp

/-! ## The presented groupoid -/

namespace Relations

variable (R : Relations G)

/-- `BaseEqR` as a setoid. -/
def setoid (v w : G.Vertex) : Setoid (BasePath G v w) where
  r := BaseEqR R
  iseqv := ⟨fun p => .law (.rfl p), .sym, .tr⟩

/-- Arrows of the presented groupoid from `v` to `w`. -/
def Class (v w : G.Vertex) : Type u := Quotient (R.setoid v w)

variable {R}

/-- The arrow that a base path presents. -/
def Class.mk {v w : G.Vertex} (p : BasePath G v w) : R.Class v w := Quotient.mk (R.setoid v w) p

theorem Class.mk_eq_iff {v w : G.Vertex} {p q : BasePath G v w} :
    (mk p : R.Class v w) = mk q ↔ BaseEqR R p q :=
  ⟨fun h => Quotient.exact (s := R.setoid v w) h, fun h => Quotient.sound (s := R.setoid v w) h⟩

/-- The inverse of a class. -/
def Class.symm {v w : G.Vertex} : R.Class v w → R.Class w v :=
  Quotient.lift (fun p => mk p.symm) fun _ _ h => mk_eq_iff.2 (.symm_congr h)

/-- The composite of two classes. -/
def Class.trans {v w x : G.Vertex} : R.Class v w → R.Class w x → R.Class v x :=
  Quotient.lift₂ (fun p q => mk (p.trans q))
    fun _ _ _ _ h h' => mk_eq_iff.2 (.trans_congr h h')

variable (R)

/-- An arrow of the presented groupoid, together with its ends. -/
structure Arrow where
  dom : G.Vertex
  cod : G.Vertex
  cls : R.Class dom cod

/-- The groupoid presented by `G` and `R`. -/
def gpd : Gpd.{u} where
  Ob := G.Vertex
  Ar := R.Arrow
  src p := p.dom
  tgt p := p.cod
  one v := ⟨v, v, .mk (.refl v)⟩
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
    exact congrArg (Arrow.mk _ _) (Class.mk_eq_iff.2 (.law (.refl_trans p)))
  mul_one p x h := by
    obtain ⟨v, w, p⟩ := p
    cases h
    induction p using Quotient.ind with | _ p =>
    exact congrArg (Arrow.mk _ _) (Class.mk_eq_iff.2 (.law (.trans_refl p)))
  mul_inv p h := by
    obtain ⟨v, w, p⟩ := p
    induction p using Quotient.ind with | _ p =>
    exact congrArg (Arrow.mk _ _) (Class.mk_eq_iff.2 (.law (.trans_symm p)))
  inv_mul p h := by
    obtain ⟨v, w, p⟩ := p
    induction p using Quotient.ind with | _ p =>
    exact congrArg (Arrow.mk _ _) (Class.mk_eq_iff.2 (.law (.symm_trans p)))
  assoc p q r h h' k k' := by
    obtain ⟨v, w, p⟩ := p
    obtain ⟨w', x, q⟩ := q
    obtain ⟨x', y, r⟩ := r
    cases h; cases k
    induction p using Quotient.ind with | _ p =>
    induction q using Quotient.ind with | _ q =>
    induction r using Quotient.ind with | _ r =>
    exact congrArg (Arrow.mk _ _) (Class.mk_eq_iff.2 (.law (.assoc p q r)))

/-- The interpretation of `G` in the groupoid it presents. -/
def interp : Interp G where
  B := R.gpd
  vertex v := v
  edge {v w} e := ⟨v, w, .mk (.edge e)⟩
  src_edge _ := rfl
  tgt_edge _ := rfl

/-- An embedded base path is interpreted by its own class. -/
theorem path_embed {v w : G.Vertex} (p : BasePath G v w) (γ : (R.interp.ctx Γ).Ob) :
    (R.interp.path (embed p)).app γ = (⟨v, w, .mk p⟩ : R.Arrow) := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg R.gpd.inv ih
  | trans p q ih ih' =>
      exact
        Gpd.mul_congr R.gpd ih ih' (by rw [ih, ih']; rfl) rfl

/-- The presented groupoid validates the relations. -/
theorem interp_satisfies : R.interp.Satisfies R := fun _ v w p q h γ =>
  (R.path_embed p γ).trans <|
    (congrArg (Arrow.mk v w) (Class.mk_eq_iff.2 (.rel h))).trans (R.path_embed q γ).symm

end Relations

/-! ## Faithfulness -/

variable {R : Relations G}

/-- If the typed calculus over a presented groupoid identifies two base paths, in
any context, then they are already equal in the presented groupoid. -/
theorem embedR_faithful {v w : G.Vertex} {p q : BasePath G v w}
    (h : PathEqR R (embed (Γ := Γ) p) (embed q)) : BaseEqR R p q := by
  have e := R.interp.soundR R.interp_satisfies h fun A _ => R.interp.point v A
  rw [R.path_embed, R.path_embed] at e
  injection e with _ _ e
  exact Relations.Class.mk_eq_iff.1 (eq_of_heq (heq_of_eq e))

/-- **No new equalities.**  Over a base type presented by generators and
relations, the typed calculus identifies two base paths exactly when they are
equal in the presented groupoid. -/
theorem embedR_eq_iff {v w : G.Vertex} {p q : BasePath G v w} :
    PathEqR R (embed (Γ := Γ) p) (embed q) ↔ BaseEqR R p q :=
  ⟨embedR_faithful, embedR_congr⟩

/-- The same as a library `Path` between arrows of the presented groupoid.  It
fails for base paths that the relations do not identify. -/
noncomputable def classPath {v w : G.Vertex} {p q : BasePath G v w}
    (h : PathEqR R (embed (Γ := Γ) p) (embed q)) :
    Path (Relations.Class.mk p : R.Class v w) (.mk q) :=
  Path.stepChain (Relations.Class.mk_eq_iff.2 (embedR_faithful h))

end ComputationalPaths.TypedPath
