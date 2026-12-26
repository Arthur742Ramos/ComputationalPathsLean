/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniversePaths

/-!
# The cells generate all paths between paths

Take the dependent calculus over a 2-complex with pairs and the triangle rule, without a universe or
the rule for sets (`UniversePaths.lean` allows a universe).  It may have dependent functions with
extensionality, if it also has one of the two value rules, `fnExtBeta` or `fnExtRefl`, not both.
These rules are needed (`PlotExact.lean`, `Corner/Exact.lean`).
Then every closed path between two base paths `p` and `q` is connected to the term of a derivation
of `p = q` from the cells (`exists_connected_derivTerm`).  So functions add no paths between base
paths, and no paths between those.

Without functions this describes the closed paths between paths completely.  Equal derivations have
connected terms (`connected_of_derivEq`), and if no two cells have the same sides, then the terms of
different derivations are not connected (`derivEq_of_connected`).  So the closed paths between `p`
and `q` are the derivations of `p = q` up to the laws of a 2-groupoid (`twoPathEquiv`), and the
closed paths from the trivial path at `v` to itself are the second homotopy group of the complex
(`loopLoopEquiv`, `loopLoopEquiv_trans`).  `PlotApart.lean` proves the same with functions
(`hom₂EquivTwoPath`).

The proof is in `UniversePaths.lean`, for calculi that may also have a universe with a triangle
rule for codes.  It gives every term a value (`TermValue.lean`).  Every rule respects the values
(`Derivable.valued`).  The value of a base path is its arrow in the data over its start, and the
value of a path between two base paths says that these arrows agree.  Arrows are taken up to
derivations, so the path is that of a derivation.

The general triangle rule (`Families.TriangleAll`) has to be off.  With it the calculus has closed
paths between paths that do not come from the cells (`TriangleLoops.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}

/-- The calculi where the proof below works.  They have the triangle rule for pairs and, if they
have dependent functions, one of the two value rules for extensionality, not both, and no expansion
path next to the rule `fnExtBeta`.  They don't have a triangle for every term `h`, a universe, the
rule for sets, or natural numbers. -/
structure Families.Cellular {G : Graph.{u}} (S : Families.{u} G) : Prop extends S.Coherent where
  /-- The rule `triangle` is there only for the pairs themselves. -/
  noTriangleAll : ¬ S.TriangleAll
  /-- There is no universe. -/
  noUniverse : ¬ S.Universe
  /-- There is no rule that types with a code are sets. -/
  noSets : ¬ S.Sets
  /-- There are no natural numbers. -/
  noNumbers : ¬ S.Numbers
  /-- With functions, it does not have both value rules for extensionality. -/
  oneValueRule : S.Functions → ¬ (S.ExtBeta ∧ S.ExtRefl)
  /-- With functions and the value rule, there is no expansion path of extensionality. -/
  noExtEta : S.Functions → S.ExtBeta → ¬ S.ExtEta

theorem Families.PairsOnly.cellular {G : Graph.{u}} {S : Families.{u} G} (h : S.PairsOnly)
    (hT : ¬ S.TriangleAll) : S.Cellular :=
  ⟨h.coherent, hT, h.noUniverse, h.noSets, h.noNumbers, fun hF => absurd hF h.noFunctions,
    fun hF => absurd hF h.noFunctions⟩

/-- Functions with extensionality and its value rule can be added to every such calculus. -/
theorem Families.Cellular.withFunctions {G : Graph.{u}} {S : Families.{u} G} (h : S.Cellular) :
    S.withFunctions.withExtBeta.Cellular :=
  ⟨⟨h.triangle, fun _ => .inl trivial⟩, h.noTriangleAll, h.noUniverse, h.noSets, h.noNumbers,
    fun _ h => h.2, fun _ _ h => h⟩

theorem Families.Cellular.generating {G : Graph.{u}} {S : Families.{u} G} (h : S.Cellular) :
    S.Generating :=
  ⟨h.toCoherent, fun hU => absurd hU h.noUniverse,
    fun hF hE hη => absurd hη (h.noExtEta hF hE), h.noTriangleAll, h.noSets,
    fun hF hE hR => absurd ⟨hE, hR⟩ (h.oneValueRule hF)⟩

/-- **All rules respect the values.** -/
theorem Derivable.valued (hS : S.Cellular) {j : Judgement S}
    (h : Derivable X.rel j) : Valued (edgeVals S) j := hS.generating.valued h

/-- **The cells generate all paths between paths**, in every calculus as above, with functions or
without them.  Every closed path between two base paths is connected to the term of a derivation. -/
theorem exists_connected_derivTerm (hS : S.Cellular)
    {p q : BasePath X.graph v w} {t : Tm S}
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) : ∃ d : Deriv X p q,
      Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t :=
  hS.generating.exists_derivTerm h

/-! ## The closed paths between paths -/

section

variable {p q : BasePath X.graph v w}

theorem TwoPath.ofHom₂_surjective (hS : S.Cellular) :
    Function.Surjective (TwoPath.ofHom₂ : Hom₂ X p q → TwoPath S X.rel p q) := fun t => by
  induction t using Quotient.ind with | _ t =>
    obtain ⟨d, h⟩ := exists_connected_derivTerm hS t.2
    exact ⟨.mk d, Quotient.sound h⟩

/-- **Paths between paths are unique if the complex is aspherical.** -/
theorem connected_of_aspherical (hS : S.Cellular) (hX : X.Aspherical) {s t : Tm S}
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t :=
  hS.generating.connected_of_aspherical hX hs ht

variable (hS : S.PairsOnly) (hT : ¬ S.TriangleAll)
include hS hT

variable (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')

/-- **The closed paths between two base paths are the derivations between them**, up to the laws
of a 2-groupoid, if no two cells have the same sides. -/
noncomputable def twoPathEquiv : TwoPath S X.rel p q ≃ Hom₂ X p q where
  toFun := TwoPath.toHom₂ hS.toBasic
  invFun := TwoPath.ofHom₂
  left_inv t := by
    obtain ⟨d, rfl⟩ := TwoPath.ofHom₂_surjective (hS.cellular hT) t
    rw [TwoPath.toHom₂_ofHom₂ hX]
  right_inv := TwoPath.toHom₂_ofHom₂ hX hS.toBasic

/-- **The closed paths from a trivial path to itself are the second homotopy group.** -/
noncomputable def loopLoopEquiv (v : X.graph.Vertex) :
    TwoPath S X.rel (.refl v) (.refl v) ≃ PiTwo X v := twoPathEquiv hS hT hX

/-- Composition of paths between paths is the sum in the second homotopy group. -/
theorem loopLoopEquiv_trans {s t : Tm S}
    (hs : IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t) :
    loopLoopEquiv hS hT hX v (.mk (Tm.trans (.id .base (.vertex v) (.vertex v))
      (quote S (.refl v)) (quote S (.refl v)) (quote S (.refl v)) s t)
        (World.Has.trans₂ (Δ := .empty S X.rel) hs ht)) =
      loopLoopEquiv hS hT hX v (.mk s hs) + loopLoopEquiv hS hT hX v (.mk t ht) := by
  refine PiTwo.uses_injective ?_
  refine (TwoPath.uses_toHom₂ hS.toBasic _).trans (Eq.trans ?_ ((Hom₂.uses_trans _ _).trans
    (congrArg₂ (· + ·) (TwoPath.uses_toHom₂ hS.toBasic (.mk s hs))
      (TwoPath.uses_toHom₂ hS.toBasic (.mk t ht)))).symm)
  change cellUses v _ = cellUses v s + cellUses v t
  rw [cellUses, Coef.weight_trans, Prod.fst_add, map_add]; rfl

include hX

/-- **Two closed paths between paths are connected exactly when they use each cell equally often
at each place.** -/
theorem connected_iff_cellUses {s t : Tm S}
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t ↔
      cellUses v s = cellUses v t := by
  refine ⟨Connected.cellUses_eq hS.toBasic, fun h => ?_⟩
  have := (twoPathEquiv hS hT hX).injective (a₁ := .mk s hs) (a₂ := .mk t ht)
    (Hom₂.uses_injective ?_)
  · exact Quotient.exact (s := ⟨_, _⟩) this
  · exact (TwoPath.uses_toHom₂ hS.toBasic _).trans (h.trans
      (TwoPath.uses_toHom₂ hS.toBasic (.mk t ht)).symm)

end

/-- For the usual presentation of a compact surface other than the sphere and the projective plane,
any two closed paths between the same base paths are connected. -/
theorem surface_connected {C : Path.CompPath.SurfaceClass}
    (hC : C ≠ .orientable 0 0 ∧ C ≠ .nonorientable 0 0 ∧ C ≠ .nonorientable 1 0)
    {S : Families.{0} (surface C).graph} (hS : S.Cellular)
    {v w : (surface C).graph.Vertex} {p q : BasePath (surface C).graph v w} {s t : Tm S}
    (hs : IsPath₂ (surface C).rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ (surface C).rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    Same₂ (surface C).rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t :=
  connected_of_aspherical hS ((surface_aspherical_iff C).2 hC) hs ht

end ComputationalPaths.DependentPath
