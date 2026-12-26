/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoopsFunctions
import ComputationalPaths.Path.TypeTheory.DependentPath.NumeralsWithoutUniverse
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitOptions
import ComputationalPaths.Path.TypeTheory.DependentPath.UnprojNoProj

/-!
# Pairs with an elimination rule need no rule of their own

In the calculus with projections and a separate eta step, every closed path between vertices is
connected to a base path only if the triangle rule for pairs is added (`coherent_iff`).  In the
calculus where pairs have an elimination rule with one computation path (`SplitOnly.Derivable`), no
rule for pairs is needed: the only condition left is the one for functions.

* `SplitOnly.connected_iff`: two closed terms without projections are connected if and only if they
  are connected in the calculus with projections, the elimination rule and the triangle rule.
* `SplitOnly.coherent_iff`: every closed path between vertices is connected to a base path if and
  only if the calculus has no functions or one of the two value rules for extensionality.
* `SplitOnly.exists_numeral_iff`: every closed number has a path to a numeral if and only if the
  calculus has one of these rules in case it has both functions and a universe.

`Corner/PairElimination.lean` has the same comparison for paths between paths.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {k : Kind} {R : Relations G}

namespace SplitOnly

/-! ## Two calculi with the same closed terms without projections -/

/-- There is a path from `a` to `b` in `A`, without projections. -/
def Connected (R : Relations G) (Γ : Ctx S) (A : Ty S) (a b : Tm S) : Prop :=
  ∃ t, Derivable R (tm Γ t (.id A a b))

/-- The families for the calculus with projections that has the elimination rule of pairs and the
triangle rule. -/
abbrev _root_.ComputationalPaths.DependentPath.Families.withSplit (S : Families.{u} G) :
    Families.{u} G := S.options True False True

/-- An expression, for the calculus with projections and the elimination rule. -/
abbrev _root_.ComputationalPaths.DependentPath.Exp.toSplit (t : Exp S k) : Exp S.withSplit k :=
  Exp.keep (S := S) (T := S.Triangle) (T' := S.TriangleAll) (P := S.Split) True False True t

/-- The way back from `Exp.toSplit`. -/
abbrev _root_.ComputationalPaths.DependentPath.Exp.ofSplit (t : Exp S.withSplit k) : Exp S k :=
  Exp.keep (S := S) S.Triangle S.TriangleAll S.Split t

theorem _root_.ComputationalPaths.DependentPath.Exp.ofSplit_toSplit (t : Exp S k) :
    t.toSplit.ofSplit = t :=
  Exp.keep_keep (S := S) (T := S.Triangle) (T' := S.TriangleAll) (P := S.Split) t

theorem _root_.ComputationalPaths.DependentPath.Exp.toSplit_ofSplit (t : Exp S.withSplit k) :
    t.ofSplit.toSplit = t := Exp.keep_keep (S := S) t

/-- What it means that a judgement has no projections. -/
def _root_.ComputationalPaths.DependentPath.Judgement.NoProj : Judgement S → Prop
  | ctx Γ => Ctx.NoProj Γ
  | ty Γ A => Ctx.NoProj Γ ∧ A.NoProj
  | tm Γ a A => Ctx.NoProj Γ ∧ a.NoProj ∧ A.NoProj

/-- The judgements of the calculus without projections have no projections. -/
theorem Derivable.noProj {j : Judgement S} (h : Derivable R j) : j.NoProj := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | var _ l ih => exact ⟨ih, trivial, l.noProj ih⟩
  | over _ _ ih => exact ⟨ih, trivial, trivial, Tm.noProj_transport trivial trivial trivial trivial
      trivial, trivial⟩
  | fnExtEta _ _ _ _ _ _ _ _ _ iA iB ih ih' ip iv =>
      obtain ⟨hΓ, hA⟩ := iA
      obtain ⟨-, hf, -⟩ := ih
      obtain ⟨-, hf', -⟩ := ih'
      obtain ⟨-, hp, -⟩ := ip
      have hB := iB.2
      exact ⟨hΓ, by no_proj [], by no_proj [Tm.noProj_values ?_ ?_ ?_ ?_ ?_]⟩
  | uaBeta _ _ _ _ _ _ _ _ _ ia ib ih ih' ik ik' ix =>
      obtain ⟨hΓ, ha, -⟩ := ia
      obtain ⟨-, hf, -⟩ := ih
      obtain ⟨-, hg, -⟩ := ih'
      obtain ⟨-, hh, -⟩ := ik
      obtain ⟨-, hh', -⟩ := ik'
      obtain ⟨-, hx, -⟩ := ix
      have hb := ib.2.1
      exact ⟨hΓ, by no_proj [], by no_proj []⟩
  | succBeta _ _ _ _ _ iC iz is i =>
      obtain ⟨hΓ, hz, -⟩ := iz
      obtain ⟨-, hn, -⟩ := i
      have hC := iC.2
      have hs := is.2.1
      exact ⟨hΓ, by no_proj [], by no_proj []⟩
  | splitBeta _ _ _ _ _ _ iA iB iC ih ia ib =>
      obtain ⟨hΓ, hA⟩ := iA
      obtain ⟨-, ha, -⟩ := ia
      obtain ⟨-, hb, -⟩ := ib
      have hB := iB.2
      have hC := iC.2
      have hc := ih.2.1
      exact ⟨hΓ, by no_proj [], by no_proj []⟩
  | _ => simp_all [Judgement.NoProj, Exp.NoProj]

/-- Each judgement holds in the calculus with projections and the elimination rule. -/
theorem Derivable.toSplit {a : Tm S} {A : Ty S} (h : Derivable R (tm [] a A)) :
    DependentPath.Derivable R (tm [] a.toSplit A.toSplit) :=
  (Derivable.keep (S := S) (T := S.Triangle) (T' := S.TriangleAll) (P := S.Split)
    (T₁ := True) (T₁' := False) (P₁ := True) h).toDerivable trivial

/-- **The calculus with projections gives no other closed terms of a type without projections, up
to the translation.** -/
theorem Derivable.ofSplit {a : Tm S.withSplit} {A : Ty S.withSplit} (hA : A.NoProj)
    (h : DependentPath.Derivable R (tm [] a A)) :
    Derivable R (tm [] (a.unproj (Ctx.tys [])).ofSplit A.ofSplit) := by
  have h' := (h.unproj trivial fun h => h).keep (T₁ := S.Triangle) (T₁' := S.TriangleAll)
    (P₁ := S.Split)
  rw [hA.unproj_eq] at h'
  exact h'

/-- The calculus without projections has the closed terms without projections of the calculus with
projections. -/
theorem Derivable.ofSplit_noProj {a : Tm S.withSplit} {A : Ty S.withSplit} (ha : a.NoProj)
    (hA : A.NoProj) (h : DependentPath.Derivable R (tm [] a A)) :
    Derivable R (tm [] a.ofSplit A.ofSplit) := by
  have h' := Derivable.ofSplit hA h
  rwa [ha.unproj_eq] at h'

theorem _root_.ComputationalPaths.DependentPath.Exp.NoProj.toSplit {t : Exp S k} (h : t.NoProj) :
    t.toSplit.NoProj := by
  induction t with
  | vertex | point | edge | rel | over => trivial
  | _ =>
    simp_all only [Exp.NoProj, Exp.toSplit, Exp.keep, Exp.tr, Interp.keep_wk, Interp.lift_vars,
      and_self]

/-- **Connected terms.**  Two closed terms without projections are connected without projections if
and only if they are connected in the calculus with projections that has the elimination rule and
the triangle rule. -/
theorem connected_iff {A : Ty S} {a b : Tm S} (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) :
    Connected R [] A a b ↔ DependentPath.Connected R [] A.toSplit a.toSplit b.toSplit := by
  constructor
  · exact fun ⟨t, h⟩ => ⟨_, h.toSplit⟩
  · rintro ⟨t, h⟩
    have h' := Derivable.ofSplit (A := .id A.toSplit a.toSplit b.toSplit)
      ⟨hA.toSplit, ha.toSplit, hb.toSplit⟩ h
    have e : (Exp.id A.toSplit a.toSplit b.toSplit).ofSplit = .id A a b := by
      rw [show Exp.id A.toSplit a.toSplit b.toSplit = (Exp.id A a b).toSplit from rfl,
        Exp.ofSplit_toSplit]
    rw [e] at h'
    exact ⟨_, h'⟩

/-! ## No other loops -/

/-- With one of the value rules, or without functions, the calculus with projections and the
elimination rule has the rules that `coherent_iff` needs. -/
theorem withSplit_coherent (h : S.Functions → S.ExtBeta ∨ S.ExtRefl) : S.withSplit.Coherent :=
  ⟨trivial, h⟩

/-- **Every closed path between vertices is connected to a base path**, without a rule for pairs. -/
theorem exists_connected_quote (hE : S.Functions → S.ExtBeta ∨ S.ExtRefl) {v w : G.Vertex}
    {t : Tm S} (h : Derivable R (tm [] t (.id .base (.vertex v) (.vertex w)))) :
    ∃ p : BasePath G v w, Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p) := by
  obtain ⟨p, hp⟩ := (withSplit_coherent hE).exists_connected_quote h.toSplit
  refine ⟨p, (connected_iff h.noProj.2.2 h.noProj.2.1 (noProj_quote p)).2 ?_⟩
  rw [show (quote S p).toSplit = quote _ p from Exp.keep_quote (S := S) p]
  exact hp

theorem noProj_extLoop (v : G.Vertex) : (extLoop S v).NoProj := by
  unfold extLoop; no_proj []

/-- **When there are no other loops, for pairs with an elimination rule.**  Over a graph with a
vertex, every closed path between vertices is connected to a base path if and only if the calculus
has no functions or one of the two value rules for extensionality.  Pairs need no rule: compare
`coherent_iff`, where the triangle rule for pairs is needed. -/
theorem coherent_iff (v₀ : G.Vertex) :
    (S.Functions → S.ExtBeta ∨ S.ExtRefl) ↔ ∀ (v w : G.Vertex) (t : Tm S),
      Derivable R (tm [] t (.id .base (.vertex v) (.vertex w))) → ∃ p : BasePath G v w,
        Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p) := by
  refine ⟨fun hE v w t h => exists_connected_quote hE h, fun h hF => ?_⟩
  by_contra hE
  have hl := Derivable.ofSplit_noProj (S := S) (noProj_extLoop (S := S.withSplit) v₀)
    (A := .id .base (.vertex v₀) (.vertex v₀)) ⟨trivial, trivial, trivial⟩
    (.extLoop (S := S.withSplit) (R := R) hF .nil v₀)
  obtain ⟨p, t, hp⟩ := h v₀ v₀ _ hl
  have := hp.toSplit
  refine extLoop_not_connected (S := S.withSplit) (R := R) hE v₀ p ⟨t.toSplit, ?_⟩
  rw [show (Exp.id (.id .base (.vertex v₀) (.vertex v₀)) (extLoop S.withSplit v₀).ofSplit
    (quote S p)).toSplit = .id (.id .base (.vertex v₀) (.vertex v₀))
      (extLoop S.withSplit v₀).ofSplit.toSplit (quote S p).toSplit from rfl,
    Exp.toSplit_ofSplit,
    show (quote S p).toSplit = quote _ p from Exp.keep_quote (S := S) p] at this
  exact this

/-! ## Numbers -/

theorem toSplit_numeral : ∀ n, (numeral S n).toSplit = numeral _ n
  | 0 => rfl
  | n + 1 => congrArg Exp.succ (toSplit_numeral n)

theorem noProj_numeral : ∀ n, (numeral S n).NoProj
  | 0 => trivial
  | n + 1 => noProj_numeral n

/-- **Every closed number has a path to a numeral**, without a rule for pairs.  With a universe and
functions one of the two value rules for extensionality is assumed. -/
theorem exists_numeral (hN : S.Numbers) (hE : S.Universe → S.Functions → S.ExtBeta ∨ S.ExtRefl)
    {t : Tm S} (h : Derivable R (tm [] t .nat)) : ∃ n, Connected R [] .nat t (numeral S n) := by
  obtain ⟨n, hn⟩ := (hasNumerals_iff_of_numbers (S := S.withSplit) (R := R) hN).2
    (fun hU => withSplit_coherent (hE hU)) _ h.toSplit
  refine ⟨n, (connected_iff h.noProj.2.2 h.noProj.2.1 (noProj_numeral n)).2 ?_⟩
  rw [toSplit_numeral]
  exact hn

/-- The first projection has a path to the one that comes from the elimination rule. -/
theorem connected_splitFst {S : Families.{u} G} (hP : S.Split) {Δ : World S R} {A B : Ty S}
    {s : Tm S} (hA : DependentPath.Derivable R (ty Δ.ctx A))
    (hB : DependentPath.Derivable R (ty (A :: Δ.ctx) B)) (hs : Δ.Has s (.sig A B)) :
    DependentPath.Connected R Δ.ctx A (.fst s) (Tm.splitFst A B s) := by
  have hf : Δ.Has (.fst s) A := .fst hA hB hs
  have hS := hs.regular.2
  have hv := Δ.ok.cons hS
  have M := PairRules.derivable (S := S) R
  -- `fst s` is the projection of the pair of the projections of `s`, which has a path to `s`
  have h₁ : Δ.Has _ _ := .splitFstBeta hP hA hB hf (.snd hA hB hs)
  have h₂ := World.Has.ap₁ (Δ := Δ) (hY := hS) hA (k := Tm.splitFst A.wk B.wkUnder (.var 0))
    (.splitFst hP (hA.wk_ty hv) (M.ty_wkUnder hB hA hS) (.var hv .zero))
    (.pairEta hA hB hs)
  have e (t : Tm S) : (Tm.splitFst A.wk B.wkUnder (.var 0)).subst (inst t) = Tm.splitFst A B t := by
    rw [Tm.splitFst_subst, Exp.wk_inst, wkUnder_lift_inst]; rfl
  rw [e, e] at h₂
  exact ⟨_, h₁.symm₂.trans₂ h₂⟩

theorem noProj_two {S : Families.{u} G} : (two S).NoProj :=
  ⟨trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩

/-- The number `extNumber` is the first component of an element without projections. -/
theorem extNumber_eq (S : Families.{u} G) :
    ∃ x : Tm S, x.NoProj ∧ extNumber S = .fst (.unpack (two S) x) := by
  refine ⟨_, ?_, rfl⟩
  have h₁ : (two S).NoProj := noProj_two
  have h₂ : (codeFn S).NoProj := ⟨trivial, trivial, h₁⟩
  have h₃ : (codeRefl S).NoProj := ⟨trivial, ⟨trivial, ⟨h₂, trivial⟩, h₂, trivial⟩, h₂, trivial⟩
  have h₄ : (twoZero S).NoProj := ⟨h₁.2, trivial, trivial, trivial, trivial⟩
  no_proj []

theorem unproj_fst_unpack {S : Families.{u} G} {A B : Ty S} {x : Tm S} {E : Nat → Ty S}
    (hA : (Exp.sig A B).NoProj) (hx : x.NoProj) :
    (Exp.fst (.unpack (.sig A B) x)).unproj E = Tm.splitFst A B (.unpack (.sig A B) x) := by
  have h₁ := hA.unproj_eq E
  have h₂ := hx.unproj_eq E
  simp only [Exp.unproj, Exp.unprojAux] at h₁ h₂ ⊢
  rw [h₁, h₂]
  rfl

/-- **When every closed number has a path to a numeral, for pairs with an elimination rule**: if and
only if a calculus with a universe and functions has one of the two value rules for extensionality.
Pairs need no rule: compare `hasNumerals_iff_of_numbers`. -/
theorem exists_numeral_iff (hN : S.Numbers) :
    (∀ t : Tm S, Derivable R (tm [] t .nat) → ∃ n, Connected R [] .nat t (numeral S n)) ↔
      (S.Universe → S.Functions → S.ExtBeta ∨ S.ExtRefl) := by
  refine ⟨fun h hU hF => ?_, fun hE t ht => exists_numeral hN hE ht⟩
  have k := Derivable.extNumber (S := S.withSplit) (R := R) hN hU hF
  have k' := Derivable.ofSplit (S := S) (A := .nat) trivial k
  obtain ⟨n, hn⟩ := h _ k'
  have hn' := (connected_iff (A := (.nat : Ty S)) trivial k'.noProj.2.1 (noProj_numeral n)).1 hn
  rw [Exp.toSplit_ofSplit, toSplit_numeral] at hn'
  refine valueRule_of_extNumber (S := S.withSplit) (R := R) hN hU hF (n := n) ?_
  obtain ⟨x, hx, e⟩ := extNumber_eq S.withSplit
  rw [e] at hn' k ⊢
  rw [two, unproj_fst_unpack (noProj_two (S := S.withSplit)) hx] at hn'
  cases k with
  | fst hA hB hs =>
    cases hs with
    | unpack _ _ hT hx' =>
      exact ((connected_splitFst (Δ := ⟨[], .nil⟩) trivial hA hB (.unpack hU two_hasCode hT hx')).tr
        .nil hA (.fst hA hB (.unpack hU two_hasCode hT hx')) (.splitFst trivial hA hB
          (.unpack hU two_hasCode hT hx')) (.numeral (S := S.withSplit) hN .nil n) hn')

end SplitOnly

end ComputationalPaths.DependentPath
