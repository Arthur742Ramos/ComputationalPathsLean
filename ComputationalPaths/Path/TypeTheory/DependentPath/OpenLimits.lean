/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NewLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.Leaves

/-!
# Contexts where the statements for closed terms fail

`OpenPaths.lean` describes the paths of the base in a context that assumes points, paths between
them and points of families.  Other contexts have other paths.

* `numberPath_not_connected`: a variable for a number.  Recursion gives a path between two
  vertices that is one base path at zero and another one at every successor.  So it is
  connected to no base path, though the context has closed instances.
* `Connected.quote_of_zero_one`: a path from zero to one.  In a context that has one, any two base
  paths between the same vertices are connected.  So the calculus is not conservative there.
* `functionPoint_not_connected`: a variable for a function on the base.  Its value at a vertex is a
  point that is connected to no vertex.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ : Ctx S} {v w : G.Vertex}

/-! ## Numbers -/

/-- The path that is `p` if the number `n` is zero, and `q` if it is a successor. -/
def Tm.zeroOrSucc (S : Families.{u} G) (p q : BasePath G v w) (n : Tm S) : Tm S :=
  .natRec (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) n

private theorem pathTy (hΓ : Derivable R (ctx Γ)) :
    Derivable R (ty (S := S) Γ (.id .base (.vertex v) (.vertex w))) :=
  .id (.base hΓ) (.vertex v hΓ) (.vertex w hΓ)

section Numbers

variable (hN : S.Numbers) (hΓ : Derivable R (ctx Γ)) (p q : BasePath G v w) {n : Tm S}
include hN hΓ

theorem Derivable.zeroOrSucc (hn : Derivable R (tm Γ n .nat)) :
    Derivable R (tm Γ (Tm.zeroOrSucc S p q n) (.id .base (.vertex v) (.vertex w))) := by
  have h₁ := hΓ.cons (.nat hN hΓ)
  exact .natRec hN (pathTy h₁) (.quote hΓ p) (.quote (h₁.cons (pathTy h₁)) q) hn

theorem Connected.zeroOrSucc_zero : Connected R Γ (.id .base (.vertex v) (.vertex w))
    (Tm.zeroOrSucc S p q .zero) (quote S p) := by
  have h₁ := hΓ.cons (.nat hN hΓ)
  have := Derivable.zeroBeta (S := S) hN (pathTy (v := v) (w := w) h₁) (.quote hΓ p)
    (.quote (h₁.cons (pathTy h₁)) q)
  exact ⟨_, this⟩

theorem Connected.zeroOrSucc_succ (hn : Derivable R (tm Γ n .nat)) :
    Connected R Γ (.id .base (.vertex v) (.vertex w))
      (Tm.zeroOrSucc S p q (.succ n)) (quote S q) := by
  have h₁ := hΓ.cons (.nat hN hΓ)
  have := Derivable.succBeta (S := S) hN (pathTy (v := v) (w := w) h₁) (.quote hΓ p)
    (.quote (h₁.cons (pathTy h₁)) q) hn
  rw [quote_subst] at this
  exact ⟨_, this⟩

/-- **If zero and one are connected, then all base paths between the same vertices are.** -/
theorem Connected.quote_of_zero_one (h : Connected R Γ .nat .zero (.succ .zero)) :
    Connected R Γ (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) := by
  have hz : Derivable R (tm Γ .zero .nat) := .zero hN hΓ
  have h₁ := hΓ.cons (.nat hN hΓ)
  have k := Connected.map hΓ (.nat hN hΓ) (pathTy (v := v) (w := w) hΓ) hz
    (.succ hN hz)
    (f := Tm.zeroOrSucc S p q (.var 0)) (Derivable.zeroOrSucc hN h₁ p q (.var h₁ .zero)) h
  simp only [Tm.zeroOrSucc, Exp.subst, quote_subst] at k
  have d := fun {n} hn => Derivable.zeroOrSucc hN hΓ p q (n := n) hn
  exact (((Connected.zeroOrSucc_zero hN hΓ p q).sym hΓ (pathTy hΓ) (d hz) (.quote hΓ p)).tr hΓ
    (pathTy hΓ) (.quote hΓ p) (d hz) (d (.succ hN hz)) k).tr hΓ (pathTy hΓ) (.quote hΓ p)
      (d (.succ hN hz)) (.quote hΓ q) (Connected.zeroOrSucc_succ hN hΓ p q hz)

end Numbers

/-- **A number in the context gives paths that are connected to no base path**, as soon as there are
two different base paths between two vertices. -/
theorem numberPath_not_connected (hN : S.Numbers) {p q : BasePath G v w} (h : ¬ BaseEqR R p q) :
    Derivable R (tm (S := S) [.nat] (Tm.zeroOrSucc S p q (.var 0))
      (.id .base (.vertex v) (.vertex w))) ∧
    ∀ r : BasePath G v w, ¬ Connected R [.nat] (.id .base (.vertex v) (.vertex w))
      (Tm.zeroOrSucc S p q (.var 0)) (quote S r) := by
  have h₁ : Derivable R (ctx (S := S) [.nat]) := .cons .nil (.nat hN .nil)
  refine ⟨.zeroOrSucc hN h₁ p q (.var h₁ .zero), fun r ⟨u, hu⟩ => h ?_⟩
  have key : ∀ {n : Tm S}, Derivable R (tm [] n .nat) → Connected R []
      (.id .base (.vertex v) (.vertex w)) (Tm.zeroOrSucc S p q n) (quote S r) := by
    intro n hn
    have := hu.subStable [] (inst n) .nil (by rintro i A l; cases l with
      | zero => exact hn
      | succ l => nomatch l)
    simp only [Tm.zeroOrSucc, Exp.subst, quote_subst] at this
    exact ⟨_, this⟩
  have hz : Derivable R (tm (S := S) [] .zero .nat) := .zero hN .nil
  have d := fun {n} hn => Derivable.zeroOrSucc (R := R) hN .nil p q (n := n) hn
  have e₀ := ((Connected.zeroOrSucc_zero hN .nil p q).sym .nil (pathTy .nil) (d hz)
    (.quote .nil p)).tr .nil (pathTy .nil) (.quote .nil p) (d hz) (.quote .nil r) (key hz)
  have e₁ := ((Connected.zeroOrSucc_succ hN .nil p q hz).sym .nil (pathTy .nil)
    (d (.succ hN hz)) (.quote .nil q)).tr .nil (pathTy .nil) (.quote .nil q) (d (.succ hN hz))
      (.quote .nil r) (key (.succ hN hz))
  exact (connected_quote_iff.1 e₀).tr (connected_quote_iff.1 e₁).sym

/-- **A path from zero to one in the context connects all base paths** between the same
vertices. -/
theorem connected_quote_of_zero_one (hN : S.Numbers) (p q : BasePath G v w) :
    Connected R [.id .nat .zero (.succ .zero)] (.id .base (.vertex v) (.vertex w))
      (quote S p) (quote S q) := by
  have hz : Derivable R (tm (S := S) [] .zero .nat) := .zero hN .nil
  have h₁ : Derivable R (ctx (S := S) [.id .nat .zero (.succ .zero)]) :=
    .cons .nil (.id (.nat hN .nil) hz (.succ hN hz))
  exact .quote_of_zero_one hN h₁ p q ⟨_, .var h₁ .zero⟩

/-! ## Functions -/

/-- Two vertices that are connected in the empty context have a base path between them, in every
calculus. -/
theorem nonempty_basePath_of_connected (h : Connected (S := S) R [] .base (.vertex v) (.vertex w)) :
    Nonempty (BasePath G v w) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨z, _, ⟨⟨a, b, c⟩, e⟩⟩ := ht.closed_point (M :=
      presentedModel S R) presentedModel_validates
  have h₁ : v = a := Pt.ob_inj (congrArg Arrow.src e)
  have h₂ : w = b := Pt.ob_inj (congrArg Arrow.tgt e)
  subst h₁ h₂
  induction c using Quotient.ind with | _ p => exact ⟨p⟩

/-- **A function in the context gives points that are connected to no vertex**, as soon as there
are two vertices without a base path between them. -/
theorem functionPoint_not_connected (hF : S.Functions) (h : IsEmpty (BasePath G v w)) :
    Derivable R (tm (S := S) [.pi .base .base] (.app (.var 0) (.vertex v)) .base) ∧
    ∀ u : G.Vertex, ¬ Connected (S := S) R [.pi .base .base] .base (.app (.var 0) (.vertex v))
      (.vertex u) := by
  have hb : Derivable R (ty (S := S) [] .base) := .base .nil
  have h₁ : Derivable R (ctx (S := S) [.pi .base .base]) :=
    .cons .nil (.pi hF hb (.base (.cons .nil hb)))
  refine ⟨.app hF (.base h₁) (.base (h₁.cons (.base h₁))) (.var h₁ .zero) (.vertex v h₁), ?_⟩
  rintro u ⟨t, ht⟩
  -- the two functions, applied to `v`, are connected to `v` and to `w`
  have key : ∀ {b : Tm S}, Derivable R (tm [.base] b .base) →
      Connected R [] .base (b.subst (inst (.vertex v))) (.vertex u) := by
    intro b hb'
    have hc : Derivable R (ctx (S := S) [.base]) := .cons .nil hb
    have hl : Derivable R (tm [] (.lam .base .base b) (.pi .base .base)) :=
      .lam hF hb (.base hc) hb'
    have k := ht.subStable [] (inst (.lam .base .base b)) .nil (by
      rintro i A l
      cases l with
      | zero => exact hl
      | succ l => nomatch l)
    have hβ := Derivable.lamBeta hF hb (.base hc) hb' (.vertex v .nil)
    exact (Connected.sym .nil hb hβ.regular.2.id_inv.2.1 hβ.regular.2.id_inv.2.2 ⟨_, hβ⟩).tr .nil hb
      hβ.regular.2.id_inv.2.2 hβ.regular.2.id_inv.2.1 (.vertex u .nil) ⟨_, k⟩
  have hc : Derivable R (ctx (S := S) [.base]) := .cons .nil hb
  obtain ⟨p⟩ := nonempty_basePath_of_connected (key (.var hc .zero))
  obtain ⟨q⟩ := nonempty_basePath_of_connected (key (.vertex w hc))
  exact h.false (p.trans q.symm)

end ComputationalPaths.DependentPath
