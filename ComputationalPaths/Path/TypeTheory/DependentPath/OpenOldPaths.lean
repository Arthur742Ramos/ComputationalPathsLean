/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.OpenPaths
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Assumed points and paths identify no base paths

A context of generators may assume a path between two vertices that no base path connects.  So it
need not have a closed instance, and `connected_quote_iff_of_closed` says nothing about it.  Still
two base paths are connected in it exactly when they are equal in the presented groupoid
(`connected_quote_iff_of_generated`).

The reason is that a groupoid embeds in every groupoid that is made from it by adding vertices and
free edges (`baseEqR_oldPath_iff`).  For the proof the larger groupoid acts on sets.  An old edge
acts on the classes of base paths by composition, next to a set so large that all the sets have the
same size.  Then any bijections will do for the new edges.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement Relations

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

namespace OldPaths

variable (R)

/-- Sequences of arrows of the presented groupoid. -/
abbrev Seqs : Type u := Nat → Σ u v : G.Vertex, R.Class u v

/-- The arrows into a vertex, next to a sequence. -/
abbrev Into (v : G.Vertex) : Type u := (Σ u : G.Vertex, R.Class u v) × Seqs R

/-- All these sets have the same size. -/
theorem nonempty_equiv (v : G.Vertex) : Nonempty (Into R v ≃ Seqs R) := by
  obtain ⟨f, hf⟩ := Function.Embedding.schroeder_bernstein (α := Into R v) (β := Seqs R)
    (f := fun x => cons ⟨x.1.1, v, x.1.2⟩ x.2) (g := fun s => (⟨v, .mk (.refl v)⟩, s))
    (by
      rintro ⟨⟨u, c⟩, s⟩ ⟨⟨u', c'⟩, s'⟩ h
      have h₀ := congrFun h 0
      have hs : s = s' := funext fun i => congrFun h (i + 1)
      simp only [cons_zero] at h₀
      cases h₀
      rw [hs])
    (fun s s' h => (Prod.mk.inj h).2)
  exact ⟨.ofBijective f hf⟩

variable {R} (Γ : Ctx S)

/-- The set at a vertex or a variable. -/
abbrev At : GenVertex Γ → Type u
  | .old v => Into R v
  | .var _ _ => Seqs R

/-- A bijection from the set at a vertex or a variable to the sequences. -/
noncomputable def toSeqs : ∀ a : GenVertex Γ, At (R := R) Γ a ≃ Seqs R
  | .old v => (nonempty_equiv R v).some
  | .var _ _ => .refl _

theorem trans_symm {v w : G.Vertex} (c : R.Class v w) : c.trans c.symm = .mk (.refl v) := by
  induction c using Quotient.ind
  exact Class.mk_eq_iff.2 (.law (.trans_symm _))

theorem symm_trans {v w : G.Vertex} (c : R.Class v w) : c.symm.trans c = .mk (.refl w) := by
  induction c using Quotient.ind
  exact Class.mk_eq_iff.2 (.law (.symm_trans _))

/-- Composition with a class. -/
def compose {v w : G.Vertex} (c : R.Class v w) : Into R v ≃ Into R w where
  toFun x := (⟨x.1.1, x.1.2.trans c⟩, x.2)
  invFun x := (⟨x.1.1, x.1.2.trans c.symm⟩, x.2)
  left_inv x := by
    simp only [Class.assoc, trans_symm, Class.trans_refl]
  right_inv x := by
    simp only [Class.assoc, symm_trans, Class.trans_refl]

/-- The action of an edge. -/
noncomputable def edgeAct : {a b : GenVertex Γ} → GenEdge Γ a b →
    (At (R := R) Γ a ≃ At (R := R) Γ b)
  | _, _, .old e => compose (.mk (.edge e))
  | a, b, .var _ _ => (toSeqs Γ a).trans (toSeqs Γ b).symm

/-- The action of a base path. -/
noncomputable def act : {a b : GenVertex Γ} → BasePath (genGraph Γ) a b →
    (At (R := R) Γ a ≃ At (R := R) Γ b)
  | _, _, .edge e => edgeAct Γ e
  | _, _, .refl _ => .refl _
  | _, _, .symm p => (act p).symm
  | _, _, .trans p q => (act p).trans (act q)

theorem act_oldPath {v w : G.Vertex} (p : BasePath G v w) :
    act (R := R) Γ (oldPath Γ p) = compose (.mk p) := by
  induction p with
  | edge e => rfl
  | refl v =>
    exact Equiv.ext fun x => Prod.ext (Sigma.ext rfl (heq_of_eq (Class.trans_refl _).symm)) rfl
  | symm p ih => rw [oldPath, act, ih]; exact Equiv.ext fun _ => rfl
  | trans p q ih ih' =>
    rw [oldPath, act, ih, ih']
    exact Equiv.ext fun x => Prod.ext (Sigma.ext rfl (heq_of_eq (Class.assoc _ _ _))) rfl

theorem act_baseEq {a b : (genGraph Γ).Vertex} {p q : BasePath (genGraph Γ) a b} (h : BaseEq p q) :
    act (R := R) Γ p = act Γ q := by
  induction h with
  | rfl => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [act, ih]
  | trans_congr _ _ ih ih' => simp only [act, ih, ih']
  | assoc | refl_trans | trans_refl => rfl
  | trans_symm => exact Equiv.self_trans_symm _
  | symm_trans => exact Equiv.symm_trans_self _

theorem act_eq {a b : (genGraph Γ).Vertex} {p q : BasePath (genGraph Γ) a b}
    (h : BaseEqR (genRel R Γ) p q) : act (R := R) Γ p = act Γ q := by
  induction h with
  | law h => exact act_baseEq Γ h
  | rel r =>
    obtain ⟨r⟩ := r
    rw [act_oldPath, act_oldPath, Class.mk_eq_iff.2 (.rel r)]
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [act, ih]
  | trans_congr _ _ ih ih' => simp only [act, ih, ih']

end OldPaths

open OldPaths in
/-- **New vertices and free edges make no two base paths equal.** -/
theorem baseEqR_oldPath_iff (Γ : Ctx S) {v w : G.Vertex} {p q : BasePath G v w} :
    BaseEqR (genRel R Γ) (oldPath Γ p) (oldPath Γ q) ↔ BaseEqR R p q := by
  constructor
  · intro h
    have e := act_eq Γ h
    rw [act_oldPath, act_oldPath] at e
    have := congrArg (fun f => (f (⟨v, .mk (.refl v)⟩, fun _ => ⟨v, v, .mk (.refl v)⟩)).1) e
    have := eq_of_heq (Sigma.mk.inj this).2
    exact Class.mk_eq_iff.1 ((Class.refl_trans _).symm.trans (this.trans (Class.refl_trans _)))
  · intro h
    induction h with
    | law h =>
      refine .law ?_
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
    | rel r => exact .rel (.old r)
    | sym _ ih => exact ih.sym
    | tr _ _ ih ih' => exact ih.tr ih'
    | symm_congr _ ih => exact .symm_congr ih
    | trans_congr _ _ ih ih' => exact .trans_congr ih ih'

/-- **Assuming points, paths and points of families identifies no loops.**  In a context of
generators the terms of two base paths are connected exactly when the base paths are equal in the
presented groupoid, in every calculus. -/
theorem connected_quote_iff_of_generated {Γ : Ctx S} (hΓ : Derivable R (ctx Γ))
    (hg : Generated Γ) {v w : G.Vertex} {p q : BasePath G v w} :
    Connected R Γ (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) ↔ BaseEqR R p q := by
  rw [← ctxPath_oldPath Γ p, ← ctxPath_oldPath Γ q]
  exact (connected_ctxPath_iff hΓ hg).trans (baseEqR_oldPath_iff Γ)

end ComputationalPaths.DependentPath
