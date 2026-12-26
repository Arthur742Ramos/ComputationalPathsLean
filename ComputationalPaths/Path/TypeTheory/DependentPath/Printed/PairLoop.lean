/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NewLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.Operations
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.Translation

/-!
# A new loop at an atomic term, by the printed rules for pairs

Take the printed rules with pairs in the form with projections (Figure 9 of arXiv 2303.05623).  Let
`b` be an atomic term, `d` the pair of `b` with itself, and `t` the pair of the projections of `d`.
There are two paths from `π₁ t` to `π₁ d`: the computation path of `π₁` at the pair `t`, and the
image under `π₁` of the expansion path of `d`, inverted.  Together they are a loop at `π₁ d`, and
the computation path from `π₁ d` to `b` moves it to `b`.

* `etaLoop G v`: this loop at the term of the vertex `v`, and `Derivable.etaLoop` for its type.
* `etaLoop_not_connected`: **it is not connected to any path made of the given ones.**  With one
  atomic term and no given path, it is not connected to the trivial path
  (`etaLoop_not_connected_refl`).

This is a result about closed paths in an atomic type that is not required to be a set.  The
conservativity theorem of that paper is about types built from atomic types that are provably
sets, and nothing here is about those.
-/

namespace ComputationalPaths.DependentPath.Printed

open TypedPath World
open Printed.Judgement

universe u

variable {G : Graph.{u}}

/-! ## The comparison of the operations -/

section Compare

variable {R : Relations G} {Δ : World (target G) R} {A : Ty G} {a b c p q x y : Tm G}

theorem Tm.tr_push (B : Ty G) (a b p x : Tm G) : (Tm.push B a b p x).tr =
    .app (DependentPath.Tm.pushFn B.tr a.tr b.tr p.tr) x.tr := by
  simp only [Tm.push, Tm.pushFn, Exp.tr, DependentPath.Tm.twoEnds, Exp.tr_ren,
    DependentPath.Exp.fixStart, DependentPath.Exp.subst, DependentPath.Tm.pushFn,
    DependentPath.Ty.arr]
  rw [← DependentPath.Exp.fixStart, start_fixStart, DependentPath.wk_subst_lift,
    ← DependentPath.Exp.fixStart, end_fixStart, DependentPath.wk_subst_lift]
  rfl

/-- The translation of a printed transport is connected to the transport of our calculus. -/
theorem tr_push_connected {A B : Ty G}
    (hB : DependentPath.Derivable R (.ty (A.tr :: Δ.ctx) B.tr))
    (hp : Δ.Has p.tr (.id A.tr a.tr b.tr)) (hx : Δ.Has x.tr (B.tr.subst (DependentPath.inst a.tr))) :
    DependentPath.Connected R Δ.ctx (B.tr.subst (DependentPath.inst b.tr)) (Tm.push B a b p x).tr
      (DependentPath.Tm.transport B.tr a.tr b.tr p.tr x.tr) := by
  rw [Tm.tr_push]
  exact .pushFn trivial hB hp hx

/-- The translation of a printed composite is connected to the composite of our calculus. -/
theorem tr_trans_connected (hp : Δ.Has p.tr (.id A.tr a.tr b.tr))
    (hq : Δ.Has q.tr (.id A.tr b.tr c.tr)) :
    DependentPath.Connected R Δ.ctx (.id A.tr a.tr c.tr) (Tm.trans A a b c p q).tr
      (DependentPath.Tm.trans A.tr a.tr b.tr c.tr p.tr q.tr) := by
  obtain ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  have h₁ := Δ.ok.cons hA
  have e : (Exp.id A.wk a.wk (.var 0)).tr = .id A.tr.wk a.tr.wk (.var 0) := by
    simp only [Exp.tr, Exp.tr_ren]
  have := tr_push_connected (Δ := Δ) (A := A) (B := .id A.wk a.wk (.var 0)) (x := p)
    (by rw [e]; exact .id (hA.wk_ty h₁) (ha.wk_tm h₁) (.var h₁ .zero)) hq (by
      rw [e]; simp only [DependentPath.Exp.subst, DependentPath.Exp.wk_inst]; exact hp)
  rw [e] at this
  simp only [DependentPath.Exp.subst, DependentPath.Exp.wk_inst] at this
  exact this

/-- `tr_trans_connected`, with other paths that are connected to the translations. -/
theorem tr_trans_connected' {p' q' : DependentPath.Tm (target G)}
    (hp : DependentPath.Connected R Δ.ctx (.id A.tr a.tr b.tr) p.tr p')
    (hq : DependentPath.Connected R Δ.ctx (.id A.tr b.tr c.tr) q.tr q') :
    DependentPath.Connected R Δ.ctx (.id A.tr a.tr c.tr) (Tm.trans A a b c p q).tr
      (DependentPath.Tm.trans A.tr a.tr b.tr c.tr p' q') :=
  (tr_trans_connected hp.has.1 hq.has.1).then (.trans₂ hp hq)

/-- The translation of a base path is connected to the base path. -/
theorem tr_quote_connected {v w : G.Vertex} (p : BasePath G v w) :
    DependentPath.Connected R Δ.ctx (.id .base (.vertex v) (.vertex w)) (quote G p).tr
      (DependentPath.quote (target G) p) := by
  have hq := fun {v w : G.Vertex} (p : BasePath G v w) =>
    DependentPath.Derivable.quote (S := target G) (R := R) Δ.ok p
  induction p with
  | edge e => exact .self (Δ := Δ) (hq (.edge e))
  | refl v => exact .self (Δ := Δ) (hq (.refl v))
  | symm p ih => rw [quote, Tm.tr_symm]; exact .symm₂ ih
  | @trans v w x p q ih ih' =>
    exact tr_trans_connected' (A := .base) (a := .vertex v) (b := .vertex w) (c := .vertex x)
      (p := quote G p) (q := quote G q) ih ih'

end Compare

/-! ## The loop -/

/-- The pair of an atomic term with itself. -/
abbrev diag (G : Graph.{u}) (v : G.Vertex) : Tm G := .pair .base (.vertex v) (.vertex v)

/-- The pair of the projections of `diag`. -/
abbrev etaDiag (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  .pair .base (.fst (diag G v)) (.snd (diag G v))

/-- The image under the first projection of the expansion path of `diag`, inverted. -/
abbrev fstEta (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.symm .base (.fst (diag G v)) (.fst (etaDiag G v))
    (Tm.ap .base (.fst (.var 0)) (diag G v) (etaDiag G v) (.pairEta .base .base (diag G v)))

/-- The computation path of the first projection of `etaDiag`. -/
abbrev fstBetaEta (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  .fstBeta .base (.fst (diag G v)) (.snd (diag G v))

/-- The loop at `fst (diag G v)`: back along the computation path and forward along the expansion
path. -/
abbrev etaTurn (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.trans .base (.fst (diag G v)) (.fst (etaDiag G v)) (.fst (diag G v))
    (Tm.symm .base (.fst (etaDiag G v)) (.fst (diag G v)) (fstBetaEta G v)) (fstEta G v)

/-- **The loop at an atomic term**, by the printed rules. -/
def etaLoop (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.trans .base (.vertex v) (.fst (diag G v)) (.vertex v)
    (Tm.symm .base (.fst (diag G v)) (.vertex v) (.fstBeta .base (.vertex v) (.vertex v)))
    (Tm.trans .base (.fst (diag G v)) (.fst (diag G v)) (.vertex v) (etaTurn G v)
      (.fstBeta .base (.vertex v) (.vertex v)))

/-- The loop has its type, in every context. -/
theorem Derivable.etaLoop {Γ : Ctx G} (hΓ : Derivable .negative (ctx Γ)) (v : G.Vertex) :
    Derivable .negative (tm Γ (etaLoop G v) (.id .base (.vertex v) (.vertex v))) := by
  have hA := Derivable.base hΓ
  have hB := Derivable.base (hΓ.cons hA)
  have hS := Derivable.sig hA hB
  have hv := Derivable.vertex v hΓ
  have hd := Derivable.pair hA hB hv hv
  have h₁ := Derivable.fst rfl hA hB hd
  have h₂ := Derivable.snd rfl hA hB hd
  have ht := Derivable.pair hA hB h₁ h₂
  have h₃ := Derivable.fst rfl hA hB ht
  have hc := hΓ.cons hS
  have hk : Derivable .negative (tm (.sig .base .base :: Γ) (.fst (.var 0)) .base) :=
    .fst rfl (.base hc) (.base (hc.cons (.base hc))) (.var hc .zero)
  have hη := Derivable.symm hΓ hA h₁ h₃
    (Derivable.ap hΓ hS hA hk hd ht (.pairEta rfl hA hB hd))
  have hβ := Derivable.fstBeta rfl hA hB hv hv
  exact .trans hΓ hA hv h₁ hv (.symm hΓ hA h₁ hv hβ) (.trans hΓ hA h₁ h₁ hv (.trans hΓ hA h₁ h₃ h₁
    (.symm hΓ hA h₃ h₁ (.fstBeta rfl hA hB h₁ h₂)) hη) hβ)

/-- The translation of the loop is connected to the loop of our calculus. -/
theorem tr_etaLoop (R : Relations G) (v : G.Vertex) :
    DependentPath.Connected R [] (.id .base (.vertex v) (.vertex v)) (etaLoop G v).tr
      (DependentPath.etaLoop (target G) v) := by
  let Δ : World (target G) R := ⟨[], .nil⟩
  have hA := DependentPath.Derivable.base Δ.ok
  have hB := DependentPath.Derivable.base (Δ.ok.cons hA)
  have hS := DependentPath.Derivable.sig hA hB
  have hv := DependentPath.Derivable.vertex v Δ.ok
  have hd := DependentPath.Derivable.pair hA hB hv hv
  have h₁ := DependentPath.Derivable.fst hA hB hd
  have h₂ := DependentPath.Derivable.snd hA hB hd
  have hc := Δ.ok.cons hS
  have hk : (Δ.more hS).Has (.fst (.var 0)) (DependentPath.Exp.base (S := target G)).wk :=
    .fst (.base hc) (.base (hc.cons (.base hc))) (.var hc .zero)
  have hη : Δ.Has _ _ := DependentPath.Derivable.pairEta hA hB hd
  have hβ : Δ.Has _ _ := DependentPath.Derivable.fstBeta hA hB hv hv
  have hβ' : Δ.Has _ _ := DependentPath.Derivable.fstBeta hA hB h₁ h₂
  have e₁ : DependentPath.Connected R [] (.id .base (.fst (etaDiag G v).tr) (.fst (diag G v).tr))
      (fstEta G v).tr (DependentPath.Tm.fstEta .base .base (DependentPath.diag (target G) v)) := by
    rw [Tm.tr_symm, Tm.tr_ap]
    have h := Connected.ap_symm (Δ := Δ) hA hk hη
    exact (h.symm₂ (Δ := Δ)).then (.symm_symm₂ (Δ := Δ) (World.Has.ap₁ hA hk hη))
  have e₂ := tr_trans_connected' (Δ := Δ) (A := .base) (a := .fst (diag G v))
    (b := .fst (etaDiag G v)) (c := .fst (diag G v))
    (p := Tm.symm .base (.fst (etaDiag G v)) (.fst (diag G v)) (fstBetaEta G v)) (q := fstEta G v)
    (by rw [Tm.tr_symm]; exact .self hβ'.symm₂) e₁
  have e₃ := tr_trans_connected' (Δ := Δ) (A := .base) (a := .fst (diag G v))
    (b := .fst (diag G v)) (c := .vertex v) (p := etaTurn G v)
    (q := .fstBeta .base (.vertex v) (.vertex v)) e₂ (.self hβ)
  exact tr_trans_connected' (Δ := Δ) (A := .base) (a := .vertex v)
    (b := .fst (diag G v)) (c := .vertex v)
    (p := Tm.symm .base (.fst (diag G v)) (.vertex v) (.fstBeta .base (.vertex v) (.vertex v)))
    (by rw [Tm.tr_symm]; exact .self hβ.symm₂) e₃

/-- **The loop is new.**  For every graph of atomic terms and paths and every vertex `v`, the closed
path `etaLoop G v` is not connected to a base path, by the printed rules. -/
theorem etaLoop_not_connected (v : G.Vertex) (p : BasePath G v v) :
    ¬ Connected .negative [] (.id .base (.vertex v) (.vertex v)) (etaLoop G v) (quote G p) :=
  fun h => DependentPath.etaLoop_not_connected (S := target G) (R := .none G) id v p
    (((tr_etaLoop _ v).flip (Δ := ⟨[], .nil⟩)).then
      ((h.tr (.none G)).then (tr_quote_connected (Δ := ⟨[], .nil⟩) p)))

/-- In particular it is not connected to the trivial path. -/
theorem etaLoop_not_connected_refl (v : G.Vertex) :
    ¬ Connected .negative [] (.id .base (.vertex v) (.vertex v)) (etaLoop G v)
      (.refl (.vertex v)) := etaLoop_not_connected v (.refl v)

end ComputationalPaths.DependentPath.Printed
