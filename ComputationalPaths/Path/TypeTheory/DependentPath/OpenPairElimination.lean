/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.PairElimination
import ComputationalPaths.Path.TypeTheory.DependentPath.OpenPaths

/-!
# Terms with free variables, for pairs with an elimination rule

`OpenPaths.lean` has the theorems on closed paths for terms in a context that assumes points of the
base, paths between them, and points of families.  This file has them for the calculus
`SplitOnly.Derivable`, where pairs have an elimination rule and no projections.

* `SplitOnly.Derivable.trStable`: terms without projections for the constants and for the variables
  keep every judgement without projections.
* `SplitOnly.connected_fromGen_iff`: so the variables of such a context behave like constants.
* `SplitOnly.connected_ctxPath_iff`: two composites of edges and variables are connected exactly
  when they are equal in the presented groupoid.
* `SplitOnly.coherent_iff_open`: every path between two vertices or variables is connected to a
  composite, if and only if the calculus has no functions or a value rule for extensionality.
* `SplitOnly.cells_generate_iff_open`: every path between two composites comes from a derivation,
  under exactly the conditions of `SplitOnly.cells_generate_iff`.
* `SplitOnly.ctxDeriv_connected_iff`: two of these are connected exactly when the derivations are
  equal, if no two cells have the same sides.

So pairs need no rule for these terms either.
-/

namespace ComputationalPaths.DependentPath

open TypedPath TwoComplex Judgement

universe u

variable {G G' : Graph.{u}} {S : Families.{u} G} {S' : Families.{u} G'} {k : Kind}

/-! ## Translations without projections -/

/-- The terms for the constants have no projections. -/
structure Interp.NoProj (I : Interp S S') : Prop where
  vertex : ∀ v, (I.vertex v).NoProj
  point : ∀ {F v} (x : S.Pt F v), (I.point x).NoProj
  edge : ∀ {v w} (e : G.Edge v w), (I.edge e).NoProj
  rel : ∀ {v w} (p q : BasePath G v w), (I.rel p q).NoProj
  over : ∀ {F v w} (e : G.Edge v w) (x : S.Pt F v) (y : S.Pt F w), (I.over e x y).NoProj

theorem Interp.NoProj.wk {I : Interp S S'} (h : I.NoProj) : I.wk.NoProj where
  vertex v := (Exp.noProj_ren _ _).2 (h.vertex v)
  point x := (Exp.noProj_ren _ _).2 (h.point x)
  edge e := (Exp.noProj_ren _ _).2 (h.edge e)
  rel p q := (Exp.noProj_ren _ _).2 (h.rel p q)
  over e x y := (Exp.noProj_ren _ _).2 (h.over e x y)

theorem noProj_lift {σ : Nat → Tm S} (h : ∀ i, (σ i).NoProj) : ∀ i, (lift σ i).NoProj
  | 0 => trivial
  | i + 1 => (Exp.noProj_ren _ _).2 (h i)

/-- A translation makes no projections. -/
theorem Exp.NoProj.tr {t : Exp S k} (ht : t.NoProj) : ∀ {I : Interp S S'} {σ : Nat → Tm S'},
    I.NoProj → (∀ i, (σ i).NoProj) → (t.tr I σ).NoProj := by
  induction t with
  | vertex v => exact fun h _ => h.vertex v
  | point x => exact fun h _ => h.point x
  | edge e => exact fun h _ => h.edge e
  | rel p q => exact fun h _ => h.rel p q
  | over e x y => exact fun h _ => h.over e x y
  | var i => exact fun _ h => h i
  | _ =>
    intro I σ h hσ
    have h₁ := h.wk
    have h₂ := h₁.wk
    have e₁ := noProj_lift hσ
    have e₂ := noProj_lift e₁
    simp_all [Exp.NoProj, Exp.tr]

/-- The interpretation of the constants, for the calculus with projections. -/
def Interp.toSplit (I : Interp S S') : Interp S.withSplit S'.withSplit where
  sym := I.sym
  vertex v := (I.vertex v).toSplit
  point x := (I.point x).toSplit
  edge e := (I.edge e).toSplit
  rel p q := (I.rel p q).toSplit
  over e x y := (I.over e x y).toSplit

theorem Interp.path_toSplit (I : Interp S S') {v w : G.Vertex} (p : BasePath G v w) :
    I.toSplit.path p = (I.path p).toSplit := by
  induction p with
  | edge | refl => rfl
  | symm _ ih =>
    simp only [Interp.path, ih, Exp.toSplit, Exp.keep, Tm.symm_tr]; rfl
  | trans _ _ ih ih' =>
    simp only [Interp.path, ih, ih', Exp.toSplit, Exp.keep, Tm.trans_tr]; rfl

theorem Exp.toSplit_tr (t : Exp S k) (I : Interp S S') (σ : Nat → Tm S') :
    (t.tr I σ).toSplit = t.toSplit.tr I.toSplit fun i => (σ i).toSplit := by
  rw [Exp.toSplit, Exp.keep, Exp.tr_tr, Exp.toSplit, Exp.keep, Exp.tr_tr]
  rfl

namespace SplitOnly

variable {R : Relations G} {R' : Relations G'}

/-- Each judgement holds in the calculus with projections and the elimination rule. -/
theorem Derivable.toSplit_ctx {j : Judgement S} (h : Derivable R j) :
    DependentPath.Derivable R
      (Judgement.keep (S := S) (T := S.Triangle) (T' := S.TriangleAll) (P := S.Split)
        True False True j) :=
  (Derivable.keep (S := S) (T := S.Triangle) (T' := S.TriangleAll) (P := S.Split)
    (T₁ := True) (T₁' := False) (P₁ := True) h).toDerivable trivial

/-- A judgement of that calculus without projections holds without projections. -/
theorem Derivable.of_toSplit {Γ : Ctx S} {a : Tm S} {A : Ty S} (hΓ : Ctx.NoProj Γ) (ha : a.NoProj)
    (h : DependentPath.Derivable R (tm (Γ.map Exp.toSplit) a.toSplit A.toSplit)) :
    Derivable R (tm Γ a A) := by
  have hΓ' : Ctx.NoProj (Γ.map Exp.toSplit) := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hB
    exact (hΓ C hC).toSplit
  have h' := (Derivable.of_noProj hΓ' ha.toSplit h).2.keep (T₁ := S.Triangle)
    (T₁' := S.TriangleAll) (P₁ := S.Split)
  have e : (Γ.map Exp.toSplit).map Exp.ofSplit = Γ := by
    rw [List.map_map]
    exact (List.map_congr_left fun A _ => A.ofSplit_toSplit).trans Γ.map_id
  change Derivable R (tm ((Γ.map Exp.toSplit).map Exp.ofSplit) a.toSplit.ofSplit
    A.toSplit.ofSplit) at h'
  rwa [e, Exp.ofSplit_toSplit, Exp.ofSplit_toSplit] at h'

/-- **Terms without projections for the constants and variables keep every judgement.** -/
theorem Derivable.trStable {I : Interp S S'} {σ : Nat → Tm S'} {Γ : Ctx S} {Δ : Ctx S'}
    (hI : I.NoProj) (hσ : ∀ i, (σ i).NoProj) (hΔ : Derivable R' (ctx Δ))
    (hO : I.toSplit.Ok R R' (Δ.map Exp.toSplit))
    (hv : TrOk R' (Γ.map Exp.toSplit) (Δ.map Exp.toSplit) I.toSplit fun i => (σ i).toSplit)
    {t : Tm S} {A : Ty S} (h : Derivable R (tm Γ t A)) :
    Derivable R' (tm Δ (Exp.tr t I σ) (A.tr I σ)) := by
  refine .of_toSplit hΔ.noProj (h.noProj.2.1.tr hI hσ) ?_
  rw [Exp.toSplit_tr, Exp.toSplit_tr]
  exact h.toSplit_ctx.trStable _ _ _ hΔ.toSplit_ctx hO hv

/-- The translation of a term depends only on the terms for its variables and for the constants that
occur in derivations. -/
theorem Derivable.tr_congr {Γ : Ctx S} {t : Tm S} {A : Ty S} (h : Derivable R (tm Γ t A))
    {I I' : Interp S S'} (hI : I.Agree R I') {σ σ' : Nat → Tm S'}
    (hσ : SubAgree (Γ.map Exp.toSplit) σ σ') :
    Exp.tr t I σ = Exp.tr t I' σ' ∧ A.tr I σ = A.tr I' σ' := by
  let K := Interp.keep S True False True S.Triangle S.TriangleAll S.Split
  have e : ∀ {k : Kind} (s : Exp S k) (J : Interp S S') (σ : Nat → Tm S'),
      s.tr J σ = s.toSplit.tr (K.comp J σ) σ := fun s J σ => by
    conv_lhs => rw [← s.ofSplit_toSplit]
    exact Exp.tr_tr _ _ _ _ _
  have hK : (K.comp I σ).Agree R (K.comp I' σ') := ⟨hI.sym, hI.vertex, hI.point, hI.edge, hI.rel,
    hI.over⟩
  have hA := h.toSplit_ctx.regular.2
  rw [e t, e t, e A, e A]
  exact ⟨h.toSplit_ctx.tr_congr hK hσ, hA.tr_congr hK hσ⟩

/-! ## Variables and generators -/

variable {Γ : Ctx S}

theorem noProj_genVar (Γ : Ctx S) (i : Nat) : (genVar Γ i).NoProj := by
  unfold genVar; split
  · trivial
  · split
    · trivial
    · split <;> trivial

theorem noProj_toGen (Γ : Ctx S) : (toGen Γ).NoProj :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem noProj_genVertex : ∀ a : GenVertex Γ, a.tm.NoProj
  | .old _ | .var _ _ => trivial

theorem noProj_fromGen (Γ : Ctx S) : (fromGen Γ).NoProj where
  vertex := noProj_genVertex
  point | .old _ | .var _ _ => trivial
  edge | .old _ | .var _ _ => trivial
  rel p q := by
    change (cutRel p q).NoProj
    unfold cutRel; split
    · split <;> trivial
    · trivial
  over e x y := by
    change (cutOver e x y).NoProj
    unfold cutOver; split
    · rename_i h
      obtain ⟨v, w, e', x', y', -, h⟩ := h.choose_spec
      rw [h]; trivial
    · trivial

theorem toGen_ok (R : Relations G) (Γ : Ctx S) : (toGen Γ).toSplit.Ok R (genRel R Γ) [] where
  rules := ⟨id, id, id, id, id, id, id, id, id, id, id, id, id⟩
  vertex v := .vertex (G := genGraph Γ) (.old v) .nil
  point x := .point (S := (genFamilies Γ).withSplit) (GenPoint.old x) .nil
  edge e := .edge (G := genGraph Γ) (.old e) .nil
  rel r := by
    simp only [Interp.path_toSplit, toGen_path, toSplit_quote]
    exact .rel .nil (.old r)
  over o := .over (S := (genFamilies Γ).withSplit) .nil (GenOver.old o)

theorem genVar_ok (R : Relations G) (hg : Generated Γ) : TrOk (genRel R Γ) (Γ.map Exp.toSplit) []
    (toGen Γ).toSplit fun i => (genVar Γ i).toSplit := by
  intro i A l
  obtain ⟨B, l', rfl⟩ : ∃ B, Lookup Γ i B ∧ B.toSplit = A := by
    have l' := Lookup.keep (S := S) (T := True) (T' := False) (P := True) (T₁ := S.Triangle)
      (T₁' := S.TriangleAll) (P₁ := S.Split) l
    refine ⟨_, ?_, A.toSplit_ofSplit⟩
    have e : (Γ.map Exp.toSplit).map Exp.ofSplit = Γ := by
      rw [List.map_map]
      exact (List.map_congr_left fun A _ => A.ofSplit_toSplit).trans Γ.map_id
    change Lookup ((Γ.map Exp.toSplit).map Exp.ofSplit) i _ at l'
    rwa [e] at l'
  change DependentPath.Derivable _ (tm [] (genVar Γ i).toSplit _)
  rw [← Exp.toSplit_tr]
  rcases hg i B l' with rfl | ⟨a, b, rfl⟩ | ⟨F, a, rfl⟩
  · rw [genVar_base l']; exact .vertex _ .nil
  · rw [genVar_edge l']; simp only [Exp.tr, GenVertex.tr_toGen]; exact .edge _ .nil
  · rw [genVar_point l']; simp only [Exp.tr, GenVertex.tr_toGen]
    exact .point (S := (genFamilies Γ).withSplit) (GenPoint.var i l') .nil

theorem fromGen_ok (hΓ : Derivable R (ctx Γ)) :
    (fromGen Γ).toSplit.Ok (genRel R Γ) R (Γ.map Exp.toSplit) := by
  have h : DependentPath.Derivable R (ctx (Γ.map Exp.toSplit)) := hΓ.toSplit_ctx
  have hl : ∀ {i A}, Lookup Γ i A →
      DependentPath.Derivable R (tm (Γ.map Exp.toSplit) (.var i) A.toSplit) := fun l =>
    .var h (Lookup.keep (S := S) (T := S.Triangle) (T' := S.TriangleAll) (P := S.Split) l)
  refine ⟨⟨id, id, id, id, id, id, id, id, id, id, id, id, id⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | ⟨i, l⟩)
    exacts [.vertex v h, hl l]
  · rintro _ _ (x | ⟨i, l⟩)
    exacts [.point (S := S.withSplit) x h, hl l]
  · rintro _ _ (e | ⟨i, l⟩)
    exacts [.edge e h, hl l]
  · rintro _ _ _ _ ⟨r⟩
    simp only [Interp.path_toSplit, fromGen_path_oldPath, toSplit_quote]
    rw [show (fromGen Γ).toSplit.rel (oldPath Γ _) (oldPath Γ _) = _ from
      congrArg Exp.toSplit (cutRel_oldPath Γ _ _)]
    exact .rel h r
  · intro F _ _ _ _ _ o
    cases o with
    | @old _ _ e x y o =>
      have := DependentPath.Derivable.over (S := S.withSplit) (R := R) h o
      have k : (Exp.over e x y : Tm S).toSplit = _ :=
        congrArg Exp.toSplit (cutOver_old Γ (F := F) e x y).symm
      change DependentPath.Derivable R (tm _ (Exp.over e x y : Tm S).toSplit _) at this
      rw [k] at this
      exact this

/-- **Variables become generators.** -/
theorem Derivable.toGen (hg : Generated Γ) {t : Tm S} {A : Ty S} (h : Derivable R (tm Γ t A)) :
    Derivable (genRel R Γ) (tm [] (Exp.tr t (DependentPath.toGen Γ) (genVar Γ))
      (A.tr (DependentPath.toGen Γ) (genVar Γ))) :=
  .trStable (noProj_toGen Γ) (noProj_genVar Γ) .nil (toGen_ok R Γ) (genVar_ok R hg) h

/-- **Generators become variables.** -/
theorem Derivable.fromGen (hΓ : Derivable R (ctx Γ)) {t : Tm (genFamilies Γ)}
    {A : Ty (genFamilies Γ)} (h : Derivable (genRel R Γ) (tm [] t A)) :
    Derivable R (tm Γ (Exp.tr t (DependentPath.fromGen Γ) .var)
      (A.tr (DependentPath.fromGen Γ) .var)) :=
  .trStable (σ := .var) (noProj_fromGen Γ) (fun _ => trivial) hΓ (fromGen_ok hΓ)
    (fun _ _ l => by cases l) h

/-- From generators to variables and back is the identity, on derivable closed terms and their
types. -/
theorem Derivable.tr_fromGen_toGen {t : Tm (genFamilies Γ)} {A : Ty (genFamilies Γ)}
    (h : Derivable (genRel R Γ) (tm [] t A)) :
    Exp.tr (Exp.tr t (DependentPath.fromGen Γ) .var) (DependentPath.toGen Γ) (genVar Γ) = t ∧
      (A.tr (DependentPath.fromGen Γ) .var).tr (DependentPath.toGen Γ) (genVar Γ) = A := by
  have key := h.tr_congr (fromGen_comp_toGen R Γ) (σ := genVar Γ) (σ' := .var)
    (fun _ _ l => nomatch l)
  rw [Exp.tr_tr, Exp.tr_tr]
  exact ⟨key.1.trans (Exp.tr_self_var t), key.2.trans (Exp.tr_self_var A)⟩

/-- Two closed terms over the larger presentation are connected exactly when the terms in the
context are. -/
theorem connected_fromGen_iff (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ)
    {A : Ty (genFamilies Γ)} {s t : Tm (genFamilies Γ)} (hs : Derivable (genRel R Γ) (tm [] s A))
    (ht : Derivable (genRel R Γ) (tm [] t A)) :
    Connected R Γ (A.tr (fromGen Γ) .var) (Exp.tr s (fromGen Γ) .var)
      (Exp.tr t (fromGen Γ) .var) ↔ Connected (genRel R Γ) [] A s t := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ⟨_, Derivable.fromGen hΓ hu⟩⟩
  have := hu.toGen hg
  simp only [Exp.tr] at this
  rw [hs.tr_fromGen_toGen.1, ht.tr_fromGen_toGen.1, hs.tr_fromGen_toGen.2] at this
  exact ⟨_, this⟩

/-! ## Every path is a composite -/

variable {a b : GenVertex Γ}

/-- Base paths have closed terms without projections. -/
theorem Derivable.quote {v w : G.Vertex} (p : BasePath G v w) :
    Derivable R (tm [] (quote S p) (.id .base (.vertex v) (.vertex w))) := by
  refine .of_toSplit (fun _ h => nomatch h) (noProj_quote p) ?_
  rw [toSplit_quote]
  exact .quote (S := S.withSplit) .nil p

/-- Composites of edges and variables are terms in the context. -/
theorem Derivable.ctxPath (hΓ : Derivable R (ctx Γ)) (p : BasePath (genGraph Γ) a b) :
    Derivable R (tm Γ (DependentPath.ctxPath Γ p) (.id .base a.tm b.tm)) := by
  rw [← quote_tr_fromGen]
  exact Derivable.fromGen hΓ (.quote (S := genFamilies Γ) p)

/-- **When two composites are connected in the context**: exactly when they are equal in the
groupoid presented by the graph with the variables and the old relations. -/
theorem connected_ctxPath_iff (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ)
    {p q : BasePath (genGraph Γ) a b} :
    Connected R Γ (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q) ↔
      BaseEqR (genRel R Γ) p q := by
  rw [← quote_tr_fromGen, ← quote_tr_fromGen]
  refine (connected_fromGen_iff hΓ hg (.quote (S := genFamilies Γ) p) (.quote q)).trans ?_
  rw [connected_iff (S := genFamilies Γ) (A := .id .base (.vertex a) (.vertex b))
    ⟨trivial, trivial, trivial⟩ (noProj_quote p) (noProj_quote q), toSplit_quote, toSplit_quote]
  exact connected_quote_iff

/-- **When every path in a context is a composite, for pairs with an elimination rule**: if and only
if the calculus has no functions or one of the two value rules for extensionality.  This is
`SplitOnly.coherent_iff` for all contexts of points of the base, paths between them, and points of
families.  Pairs need no rule. -/
theorem coherent_iff_open : (S.Functions → S.ExtBeta ∨ S.ExtRefl) ↔
    ∀ (Γ : Ctx S), Derivable R (ctx Γ) → Generated Γ → ∀ (a b : GenVertex Γ) (t : Tm S),
      Derivable R (tm Γ t (.id .base a.tm b.tm)) → ∃ p : BasePath (genGraph Γ) a b,
        Connected R Γ (.id .base a.tm b.tm) t (ctxPath Γ p) := by
  constructor
  · intro hE Γ hΓ hg a b t h
    have h' := h.toGen hg
    simp only [Exp.tr, GenVertex.tr_toGen] at h'
    obtain ⟨p, u, hu⟩ := exists_connected_quote (S := genFamilies Γ) hE h'
    have := Derivable.fromGen hΓ hu
    simp only [Exp.tr, tr_toGen_fromGen, quote_tr] at this
    exact ⟨p, _, this⟩
  · intro H
    let Γ : Ctx S := [.base]
    have hΓ : Derivable R (ctx Γ) := .cons .nil (.base .nil)
    have hg : Generated Γ := Generated.nil.cons (.inl rfl)
    refine (coherent_iff (S := genFamilies Γ) (R := genRel R Γ) (.var 0 .zero)).2 ?_
    intro a b t h
    obtain ⟨p, hp⟩ := H Γ hΓ hg a b _ (Derivable.fromGen hΓ h)
    rw [← quote_tr_fromGen] at hp
    exact ⟨p, (connected_fromGen_iff hΓ hg h (.quote (S := genFamilies Γ) p)).1 hp⟩

/-! ## Paths between paths -/

section Cells

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Γ : Ctx S} {a b : GenVertex Γ}

/-- The term of a derivation from the old cells is a closed term over the larger presentation. -/
theorem derivTerm_gen {p q : BasePath (genGraph Γ) a b} (d : Deriv (genComplex Γ) p q) :
    Derivable (genRel X.rel Γ) (tm [] (derivTerm (X := genComplex Γ) (genFamilies Γ) d)
      (.id (.id .base (.vertex a) (.vertex b)) (quote (genFamilies Γ) p)
        (quote (genFamilies Γ) q))) := by
  have h₀ := derivTerm_isPath (X := genComplex Γ) (S := (genFamilies Γ).withSplit) d
  rw [← toSplit_derivTerm (X := genComplex Γ) (S := genFamilies Γ)] at h₀
  have h := (isPath₂_iff (X := genComplex Γ) (S := genFamilies Γ) (noProj_derivTerm d)).2 h₀
  rw [IsPath₂, genComplex_rel] at h
  exact h

/-- **When every path between composites comes from a derivation, for pairs with an elimination
rule.**  This is `SplitOnly.cells_generate_iff` for all contexts of points of the base, paths
between them, and points of families, with the same conditions.  Pairs need no rule. -/
theorem cells_generate_iff_open :
    (∀ (Γ : Ctx S), Derivable X.rel (ctx Γ) → Generated Γ →
      ∀ (a b : GenVertex Γ) (p q : BasePath (genGraph Γ) a b) (t : Tm S),
        Derivable X.rel (tm Γ t (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))) →
        ∃ d : Deriv (genComplex Γ) p q,
          Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))
            (ctxDeriv Γ d) t) ↔
      S.Sets ∨ (S.Functions → (S.ExtBeta ∨ S.ExtRefl) ∧
        (S.ExtBeta → S.ExtRefl → S.ExtReflTriangle) ∧ (S.ExtBeta → S.ExtEta → S.ExtTriangle)) ∧
          (S.Universe → S.CodeTriangle) := by
  constructor
  · intro H
    let Γ : Ctx S := [.base]
    have hΓ : Derivable X.rel (ctx Γ) := .cons .nil (.base .nil)
    have hg : Generated Γ := Generated.nil.cons (.inl rfl)
    refine (cells_generate_iff (X := genComplex Γ) (S := genFamilies Γ) (.var 0 .zero)).1 ?_
    intro a b p q t h
    rw [IsPath₂, genComplex_rel] at h
    have h' := Derivable.fromGen hΓ h
    simp only [Exp.tr, quote_tr] at h'
    obtain ⟨d, hd⟩ := H Γ hΓ hg a b p q _ h'
    refine ⟨d, ?_⟩
    have key := connected_fromGen_iff hΓ hg (derivTerm_gen d) h
    simp only [Exp.tr, quote_tr] at key
    rw [Same₂, genComplex_rel]
    exact key.1 hd
  · intro hS Γ hΓ hg a b p q t h
    have hq := fun p : BasePath (genGraph Γ) a b =>
      (Derivable.quote (S := genFamilies Γ) (R := genRel X.rel Γ) p).tr_fromGen_toGen.1
    have h' := h.toGen hg
    simp only [Exp.tr, GenVertex.tr_toGen, ← quote_tr_fromGen, hq] at h'
    obtain ⟨d, hd⟩ := (cells_generate_iff (X := genComplex Γ) (S := genFamilies Γ) a).2 hS
      (p := p) (q := q) (by rw [IsPath₂, genComplex_rel]; exact h')
    rw [Same₂, genComplex_rel] at hd
    obtain ⟨u, hu⟩ := hd
    have := Derivable.fromGen hΓ hu
    simp only [Exp.tr, tr_toGen_fromGen, quote_tr] at this
    exact ⟨d, _, this⟩

/-- **Different derivations stay apart in the context**, if there is no rule for sets and no two
cells have the same sides. -/
theorem ctxDeriv_connected_iff (hs : ¬ S.Sets)
    (hX : ∀ ⦃v w⦄ (c c' : X.Cell v w), X.left c = X.left c' → X.right c = X.right c' → c = c')
    (hΓ : Derivable X.rel (ctx Γ)) (hg : Generated Γ) {p q : BasePath (genGraph Γ) a b}
    {d e : Deriv (genComplex Γ) p q} :
    Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))
      (ctxDeriv Γ d) (ctxDeriv Γ e) ↔ DerivEq d e := by
  have hX' : ∀ ⦃a b⦄ (c c' : (genComplex Γ).Cell a b), (genComplex Γ).left c =
      (genComplex Γ).left c' → (genComplex Γ).right c = (genComplex Γ).right c' → c = c' := by
    rintro _ _ ⟨c⟩ c' h h'
    cases c' with | old c' =>
    exact congrArg _ (hX c c' (oldPath_injective Γ h) (oldPath_injective Γ h'))
  have key := connected_fromGen_iff hΓ hg (derivTerm_gen d) (derivTerm_gen e)
  simp only [Exp.tr, quote_tr] at key
  refine key.trans ?_
  rw [← genComplex_rel]
  refine ⟨fun h => (derivations_apart_iff (X := genComplex Γ) (S := genFamilies Γ) hs).2 hX' h,
    fun h => ?_⟩
  have h₀ := connected_of_derivEq (X := genComplex Γ) (S := (genFamilies Γ).withSplit) h
  rw [← toSplit_derivTerm (X := genComplex Γ) (S := genFamilies Γ),
    ← toSplit_derivTerm (X := genComplex Γ) (S := genFamilies Γ)] at h₀
  exact (same₂_iff (X := genComplex Γ) (S := genFamilies Γ) (noProj_derivTerm d)
    (noProj_derivTerm e)).2 h₀

end Cells

end SplitOnly

end ComputationalPaths.DependentPath
