/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldReading

/-!
# Equal derivations have connected terms

`DerivationsApart.lean` sends each derivation over a 2-complex to a closed path between paths of
the dependent calculus, and shows that connected terms come from equal derivations.  Here is the
converse, for every calculus: equal derivations have connected terms.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}

/-- **Equal derivations have connected terms**, in every calculus over the complex. -/
theorem connected_of_derivEq {p q : BasePath X.graph v w} {d e : Deriv X p q} (h : DerivEq d e) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)
      (derivTerm S e) := by
  have := (World.empty S X.rel).reading.der_eq h
  rw [World.reading_der, World.reading_der] at this
  have := Cell.mk_eq.1 this
  simp only [World.graphReading_path] at this
  exact this

/-- **The calculus and the complex have the same equality of derivations**, if no two cells have
the same sides and the calculus has no functions, universe or rule for sets. -/
theorem connected_iff_derivEq (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' →
    X.right c = X.right c' → c = c') (hS : S.Basic) {p q : BasePath X.graph v w}
    {d e : Deriv X p q} : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q)
      (derivTerm S d) (derivTerm S e) ↔ DerivEq d e :=
  ⟨derivEq_of_connected hX hS, connected_of_derivEq⟩

/-- The closed path between paths of a derivation, up to equality on both sides. -/
noncomputable def TwoPath.ofHom₂ {p q : BasePath X.graph v w} : Hom₂ X p q → TwoPath S X.rel p q :=
  Quotient.lift (fun d => .mk (derivTerm S d) (derivTerm_isPath d))
    fun _ _ h => Quotient.sound (connected_of_derivEq h)

/-- The derivation of the path of a derivation is the derivation itself. -/
theorem TwoPath.toHom₂_ofHom₂ (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' →
    X.right c = X.right c' → c = c') (hS : S.Basic) {p q : BasePath X.graph v w}
    (d : Hom₂ X p q) : TwoPath.toHom₂ hS (TwoPath.ofHom₂ d) = d := by
  induction d using Hom₂.ind with | _ d => exact TwoPath.toHom₂_derivTerm hX hS d

end ComputationalPaths.DependentPath
