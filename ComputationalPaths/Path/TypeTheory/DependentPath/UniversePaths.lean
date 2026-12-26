/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsCoherent
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtReflSound
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtEtaSound
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtSound
import ComputationalPaths.Path.TypeTheory.DependentPath.NumberSound
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitSound
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseUaSound

/-!
# The cells generate all paths between paths, with a universe

Take the dependent calculus over a 2-complex.  It may have dependent functions with extensionality,
a univalent universe of codes, and natural numbers.  It needs three rules (`Families.Generating`):
the triangle rule for pairs, a value rule for extensionality if it has functions, and the triangle
rule `codeTriangle` for codes if it has a universe.  The value rule is either `fnExtBeta` or the
simple rule `fnExtRefl`, which says that extensionality of `refl` is `refl`.  A calculus with both
needs their law `fnExtReflTriangle` (`Corner/BothRules.lean`).
A calculus with the expansion path `fnExtEta` next to the rule
`fnExtBeta` needs one rule more, the triangle rule `fnExtTriangle` (`Corner/ExpansionLoop.lean`).

Then every closed path between two base paths is connected to the term of a derivation from the
cells (`Families.Generating.exists_derivTerm`).  So a universe adds no paths between base paths and
no paths between those, once `pack` and `unpack` have their triangle rule.

Each of the rules is needed: `UniverseExact.lean` shows it without functions, and
`Corner/Exact.lean` with functions and a universe together.  The general triangle rule for every
term (`Families.TriangleAll`) has to be off, because it adds paths between paths
(`TriangleLoops.lean`).  The rule that types with a code are sets (`Families.Sets`) is off as well.

The proof gives every term a value (`TermValue.lean`), and every rule respects the values
(`Families.Generating.valued`).  The value of a point of the universe is a set over each later stage
with bijections between the corners; the two rules for univalence are in `UniverseUaSound.lean`.

Natural numbers need no rule of their own.  A closed number has a path to exactly one numeral, and
paths between numbers carry no more data, so the value of a number is a natural number.  The value
of a recursion is defined at the numerals and moved to the other numbers.  A number has many paths
to its numeral, and `Descent.lean` glues the values that belong to them (`NumberValues.lean`,
`Recursion.lean`, `NumberSound.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}

/-- The same families, for the calculus with the triangle rule for codes. -/
def Families.withCodeTriangle {G : Graph.{u}} (S : Families.{u} G) : Families.{u} G :=
  { S with CodeTriangle := True }

/-- The calculi where the cells generate all paths between paths.  They have the triangle rule for
pairs, a value rule for extensionality if they have dependent functions, and the triangle rule for
codes if they have a universe.  If they have both value rules, they also have the law for them.  If
they have the expansion path of extensionality next to its value rule, they also have the triangle
rule for these two.  They have neither a triangle for every term `h` nor the rule for sets.  They
may have natural numbers. -/
structure Families.Generating {G : Graph.{u}} (S : Families.{u} G) : Prop
    extends S.Coherent where
  /-- If there is a universe, `pack` and `unpack` satisfy the triangle rule. -/
  codeTriangle : S.Universe → S.CodeTriangle
  /-- If the value rule and the expansion path of extensionality are there, they satisfy the
  triangle rule. -/
  extTriangle : S.Functions → S.ExtBeta → S.ExtEta → S.ExtTriangle
  /-- The rule `triangle` is there only for the pairs themselves. -/
  noTriangleAll : ¬ S.TriangleAll
  /-- There is no rule that types with a code are sets. -/
  noSets : ¬ S.Sets
  /-- If there are functions with both value rules, these satisfy their law.  Without it there are
  two paths between paths from extensionality of `refl` to `refl`. -/
  oneValueRule : S.Functions → S.ExtBeta → S.ExtRefl → S.ExtReflTriangle

/-- A universe with its triangle rule can be added to every such calculus. -/
theorem Families.Generating.withUniverse {G : Graph.{u}} {S : Families.{u} G} (h : S.Generating) :
    S.withUniverse.withCodeTriangle.Generating :=
  ⟨⟨h.triangle, h.extBeta⟩, fun _ => trivial, h.extTriangle, h.noTriangleAll, h.noSets,
    h.oneValueRule⟩

/-- Functions with extensionality and its value rule can be added to every such calculus. -/
theorem Families.Generating.withFunctions {G : Graph.{u}} {S : Families.{u} G}
    (h : S.Generating) : S.withFunctions.withExtBeta.Generating :=
  ⟨⟨h.triangle, fun _ => .inl trivial⟩, h.codeTriangle, fun _ _ => False.elim, h.noTriangleAll,
    h.noSets, fun _ _ => False.elim⟩

/-- They can also be added with the simple value rule instead. -/
theorem Families.Generating.withFunctions_extRefl {G : Graph.{u}} {S : Families.{u} G}
    (h : S.Generating) : S.withFunctions.withExtRefl.Generating :=
  ⟨⟨h.triangle, fun _ => .inr trivial⟩, h.codeTriangle, fun _ h => h.elim, h.noTriangleAll,
    h.noSets, fun _ h => h.elim⟩

/-- The same families, for the calculus with the expansion path of extensionality and the triangle
rule for it. -/
def Families.withExtEta {G : Graph.{u}} (S : Families.{u} G) : Families.{u} G :=
  { S with ExtEta := True, ExtTriangle := True }

/-- The expansion path with its triangle rule can be added to every such calculus. -/
theorem Families.Generating.withExtEta {G : Graph.{u}} {S : Families.{u} G} (h : S.Generating) :
    S.withExtEta.Generating :=
  ⟨⟨h.triangle, h.extBeta⟩, h.codeTriangle, fun _ _ _ => trivial, h.noTriangleAll, h.noSets,
    h.oneValueRule⟩

/-- The same families, for the calculus with both value rules for extensionality and the law for
them. -/
def Families.withBothValueRules {G : Graph.{u}} (S : Families.{u} G) : Families.{u} G :=
  { S with ExtBeta := True, ExtRefl := True, ExtReflTriangle := True }

/-- Both value rules, with the law for them, can be added to every such calculus.  If it has the
expansion path, it also needs the triangle rule for it. -/
theorem Families.Generating.withBothValueRules {G : Graph.{u}} {S : Families.{u} G}
    (h : S.Generating) (hη : S.ExtEta → S.ExtTriangle) : S.withBothValueRules.Generating :=
  ⟨⟨h.triangle, fun _ => .inl trivial⟩, h.codeTriangle, fun _ _ => hη,
    h.noTriangleAll, h.noSets, fun _ _ _ => trivial⟩

/-- The same families, for the calculus with natural numbers. -/
def Families.withNumbers {G : Graph.{u}} (S : Families.{u} G) : Families.{u} G :=
  { S with Numbers := True }

/-- Natural numbers can be added to every such calculus, and need no rule of their own. -/
theorem Families.Generating.withNumbers {G : Graph.{u}} {S : Families.{u} G} (h : S.Generating) :
    S.withNumbers.Generating :=
  ⟨⟨h.triangle, h.extBeta⟩, h.codeTriangle, h.extTriangle, h.noTriangleAll, h.noSets,
    h.oneValueRule⟩

/-- What a judgement says about values. -/
def Valued (E : EdgeVals S) : Judgement S → Prop
  | .ctx _ => True
  | .ty Γ A => Values.TySound E Γ A
  | .tm Γ a A => Values.TmSound E Γ a A

open Values in
/-- **All rules respect the values.** -/
theorem Families.Generating.valued (hS : S.Generating) {j : Judgement S}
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
  | fnExtRefl hF hR _ _ _ _ _ iA iB i =>
      exact TmSound.fnExtRefl (fun hE => hS.oneValueRule hF hE hR) hR hF iA iB i
  | fnExtEta hF hE hη _ _ _ _ _ _ iA iB i₁ i₂ ip =>
      exact TmSound.fnExtEta ⟨hF, hE, hη, hS.extTriangle hF hE hη, iA, iB, ip, i₁, i₂⟩
  | fnExtTriangle hF hE hη hT tA tB t₁ t₂ tp ta tv tv' _ _ _ _ _ _ iv iv' =>
      exact TmSound.fnExtTriangle iv iv' (.fnExtTriangle hF hE hη hT tA tB t₁ t₂ tp ta tv tv')
  | fnExtReflTriangle hF hE hR hT tA tB tf ta tv tv' _ _ _ _ iv iv' =>
      exact TmSound.fnExtReflTriangle iv iv' (.fnExtReflTriangle hF hE hR hT tA tB tf ta tv tv')
  | univ hU hΓ => exact TySound.univ hU hΓ
  | el hU _ ia => exact TySound.el hU ia
  | code hU hc _ iA => exact TmSound.code hU hc iA
  | pack hU hc _ _ iA ia => exact TmSound.pack hU hc iA ia
  | unpack hU hc _ _ iA ix => exact TmSound.unpack hU hc iA ix
  | unpackPack hU hc _ _ iA ia => exact TmSound.unpackPack hU hc iA ia
  | packUnpack hU hc _ _ iA ix => exact TmSound.packUnpack hU hc iA (hS.codeTriangle hU) ix
  | codeTriangle hU hC hc _ _ _ _ iA ix iη iβ => exact TmSound.codeTriangle hU hc iA hC ix iη iβ
  | ua hU hF _ _ _ _ _ _ ia ib i₁ i₂ i₃ i₄ => exact UaSound.ua ⟨hU, hF, ia, ib, i₁, i₂, i₃, i₄⟩
  | uaBeta hU hF _ _ _ _ _ _ _ ia ib i₁ i₂ i₃ i₄ ix =>
      exact UaSound.uaBeta ⟨hU, hF, ia, ib, i₁, i₂, i₃, i₄⟩ ix
  | isSet hs => exact absurd hs hS.noSets
  | nat hN hΓ => exact TySound.nat hN hΓ
  | zero hN hΓ => exact TmSound.zero hN hΓ
  | succ hN _ i => exact TmSound.succ hN i
  | natRec hN _ _ _ _ iC iz is i => exact TmSound.natRec hN iC iz is i
  | zeroBeta hN _ _ _ iC iz is => exact TmSound.zeroBeta hN iC iz is
  | succBeta hN _ _ _ _ iC iz is i => exact TmSound.succBeta hN iC iz is i
  | split hP _ _ _ _ _ iA iB iC ih is => exact TmSound.split hP hS.triangle iA iB iC ih is
  | splitBeta hP _ _ _ _ _ _ iA iB iC ih ia ib =>
      exact TmSound.splitBeta hP hS.triangle iA iB iC ih ia ib

open Values in
/-- **The cells generate all paths between paths**, in every calculus as above, with functions and a
universe or without them.  Every closed path between two base paths is connected to the term of a
derivation. -/
theorem Families.Generating.exists_derivTerm (hS : S.Generating)
    {p q : BasePath X.graph v w} {t : Tm S}
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) : ∃ d : Deriv X p q,
      Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t := by
  let c := Stage.one S
  let e : Asg c := ⟨.var, fun _ => .star, fun _ => .base⟩
  have f : Fits (edgeVals S) [] e := trivial
  have ht : TmSound (edgeVals S) [] t (.id (.id .base (.vertex v) (.vertex w)) (quote S p)
    (quote S q)) := hS.valued h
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

/-- **Paths between paths are unique if the complex is aspherical**, also with a universe. -/
theorem Families.Generating.connected_of_aspherical (hS : S.Generating) (hX : X.Aspherical)
    {p q : BasePath X.graph v w} {s t : Tm S}
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t := by
  obtain ⟨d, hd⟩ := hS.exists_derivTerm hs
  obtain ⟨e, he⟩ := hS.exists_derivTerm ht
  have hY := hs.regular.2
  have hd' := derivTerm_isPath (S := S) d
  have he' := derivTerm_isPath (S := S) e
  exact (hd.sym .nil hY hd' hs).tr .nil hY hs hd' ht
    ((connected_of_derivEq (hX _ _ d e)).tr .nil hY hd' he' ht he)

end ComputationalPaths.DependentPath
