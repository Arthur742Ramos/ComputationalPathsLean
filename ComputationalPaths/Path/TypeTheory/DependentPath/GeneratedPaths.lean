/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ConstantSound
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsCoherent
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtSound

/-!
# The cells generate all paths between paths

Take the dependent calculus over a 2-complex with pairs and the triangle rule, without a universe or
the rule for sets.  It may have dependent functions with extensionality, if it also has the value
rule `fnExtBeta`; both rules are needed (`PlotExact.lean`).  Then every closed path between two base
paths `p` and `q` is connected to the term of a derivation of `p = q` from the cells
(`exists_connected_derivTerm`).  So functions add no paths between base paths, and no paths between
those.

Without functions this describes the closed paths between paths completely.  Equal derivations have
connected terms (`connected_of_derivEq`), and if no two cells have the same sides, then the terms of
different derivations are not connected (`derivEq_of_connected`).  So the closed paths between `p`
and `q` are the derivations of `p = q` up to the laws of a 2-groupoid (`twoPathEquiv`), and the
closed paths from the trivial path at `v` to itself are the second homotopy group of the complex
(`loopLoopEquiv`, `loopLoopEquiv_trans`).  `PlotApart.lean` proves the same with functions
(`hom₂EquivTwoPath`).

The proof gives every term a value (`TermValue.lean`).  Every rule respects the values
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
have dependent functions, the value rule for extensionality.  They don't have a triangle for every
term `h`, a universe, or the rule for sets. -/
structure Families.Cellular {G : Graph.{u}} (S : Families.{u} G) : Prop extends S.Coherent where
  /-- The rule `triangle` is there only for the pairs themselves. -/
  noTriangleAll : ¬ S.TriangleAll
  /-- There is no universe. -/
  noUniverse : ¬ S.Universe
  /-- There is no rule that types with a code are sets. -/
  noSets : ¬ S.Sets

theorem Families.PairsOnly.cellular {G : Graph.{u}} {S : Families.{u} G} (h : S.PairsOnly)
    (hT : ¬ S.TriangleAll) : S.Cellular := ⟨h.coherent, hT, h.noUniverse, h.noSets⟩

/-- Functions with extensionality and its value rule can be added to every such calculus. -/
theorem Families.Cellular.withFunctions {G : Graph.{u}} {S : Families.{u} G} (h : S.Cellular) :
    S.withFunctions.withExtBeta.Cellular :=
  ⟨⟨h.triangle, fun _ => trivial⟩, h.noTriangleAll, h.noUniverse, h.noSets⟩

/-- What a judgement says about values. -/
def Valued (E : EdgeVals S) : Judgement S → Prop
  | .ctx _ => True
  | .ty Γ A => Values.TySound E Γ A
  | .tm Γ a A => Values.TmSound E Γ a A

open Values in
/-- **All rules respect the values.** -/
theorem Derivable.valued (hS : S.Cellular) {j : Judgement S}
    (h : Derivable X.rel j) : Valued (edgeVals S) j := by
  induction h with
  | nil => trivial
  | cons => trivial
  | base hΓ => exact ⟨.base hΓ, .base⟩
  | fam F _ ia => exact ⟨.fam F ia.1, .fam⟩
  | sig _ _ iA iB => exact TySound.sig iA iB
  | id _ _ _ _ ia ib => exact TySound.id ia ib
  | var hΓ l => exact ⟨.var hΓ l, .var l⟩
  | vertex v hΓ => exact TmSound.vertex _ hΓ v
  | point x hΓ => exact TmSound.point hΓ x
  | edge e hΓ => exact TmSound.edge hΓ e
  | rel hΓ r => exact TmSound.rel hΓ r
  | over hΓ o => exact TmSound.over hΓ o
  | pair _ _ _ _ _ iB ia ib => exact TmSound.pair iB ia ib
  | fst _ _ _ iA iB is => exact TmSound.fst iA iB is
  | snd _ _ _ iA iB is => exact TmSound.snd iA iB is
  | refl _ _ _ ia => exact TmSound.refl ia
  | J _ _ _ _ _ _ _ ia ib ip iC id => exact TmSound.J ia ib ip iC id
  | fstBeta _ _ _ _ _ iB ia ib => exact TmSound.fstBeta iB ia ib
  | sndBeta _ _ _ _ _ iB ia ib => exact TmSound.sndBeta iB ia ib
  | pairEta _ _ _ iA iB is => exact TmSound.pairEta iA iB is hS.triangle
  | jBeta _ _ _ _ _ ia iC id => exact TmSound.jBeta ia iC id
  | triangle hS' o _ _ _ _ _ _ _ iA iB is =>
      obtain ⟨rfl, rfl⟩ := o.resolve_left hS.noTriangleAll
      exact TmSound.triangle iA iB is hS'
  | pi hF _ _ iA iB => exact TySound.pi hF iA iB
  | lam hF _ _ _ iA iB ib => exact TmSound.lam hF iA iB ib
  | app hF _ _ _ _ iA iB ih ia => exact TmSound.app hF iA iB ih ia
  | lamBeta hF _ _ _ _ iA iB ib ia => exact TmSound.lamBeta hF iA iB ib ia
  | fnExt hF _ _ _ _ _ iA iB i₁ i₂ ih =>
      exact TmSound.fnExt ⟨hF, iA, iB, i₁, i₂, ih⟩ (hS.extBeta hF)
  | fnExtBeta hF hE _ _ _ _ _ _ _ _ iA iB i₁ i₂ ih ia =>
      exact TmSound.fnExtBeta ⟨hF, iA, iB, i₁, i₂, ih⟩ hE ia
  | univ hU => exact absurd hU hS.noUniverse
  | el hU => exact absurd hU hS.noUniverse
  | code hU => exact absurd hU hS.noUniverse
  | pack hU => exact absurd hU hS.noUniverse
  | unpack hU => exact absurd hU hS.noUniverse
  | unpackPack hU => exact absurd hU hS.noUniverse
  | packUnpack hU => exact absurd hU hS.noUniverse
  | codeTriangle hU => exact absurd hU hS.noUniverse
  | ua hU => exact absurd hU hS.noUniverse
  | uaBeta hU => exact absurd hU hS.noUniverse
  | isSet hs => exact absurd hs hS.noSets

open Values in
/-- **The cells generate all paths between paths**, in every calculus as above, with functions or
without them.  Every closed path between two base paths is connected to the term of a derivation. -/
theorem exists_connected_derivTerm (hS : S.Cellular)
    {p q : BasePath X.graph v w} {t : Tm S}
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) : ∃ d : Deriv X p q,
      Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t := by
  let c := Stage.one S
  let e : Asg c := ⟨.var, fun _ => .star, fun _ => .base⟩
  have f : Fits (edgeVals S) [] e := trivial
  have ht : TmSound (edgeVals S) [] t (.id (.id .base (.vertex v) (.vertex w)) (quote S p)
    (quote S q)) := h.valued hS
  have hv := fun v => TmSound.vertex (edgeVals S) (Γ := []) .nil v
  have h₁ := read_cell (hv v) (hv w) (.quoted .nil p) (.quoted .nil q) ht f
  have et : t.subst e.tm = t := t.subst_var
  have ht' : c.world.Has (t.subst e.tm) (.id (Coef.pathTy S v w) (quote S p) (quote S q)) := by
    rw [et]; exact h
  have h₂ : (baseLink c p).comp ((vertexNet c w).cellLink (quotedCell _ ht')) = baseLink c q := by
    refine Net.Link.value_injective ((Net.Link.value_comp _ _).symm.trans (Eq.trans ?_
      (h₁.symm.trans (read_quote .nil f q))))
    exact congrArg₂ (Value.compAt · _) (read_quote .nil f p).symm (cellRead_quote ht').symm
  obtain ⟨d, hd⟩ := (baseLink_eq_iff (c := c) _).1 h₂
  refine ⟨d, ?_⟩
  rw [World.reading_der] at hd
  have := Cell.mk_eq.1 hd
  simp only [World.graphReading_path, et] at this
  exact this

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
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t := by
  obtain ⟨d, hd⟩ := exists_connected_derivTerm hS hs
  obtain ⟨e, he⟩ := exists_connected_derivTerm hS ht
  have hY := hs.regular.2
  have hd' := derivTerm_isPath (S := S) d
  have he' := derivTerm_isPath (S := S) e
  exact (hd.sym .nil hY hd' hs).tr .nil hY hs hd' ht
    ((connected_of_derivEq (hX _ _ d e)).tr .nil hY hd' he' ht he)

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
