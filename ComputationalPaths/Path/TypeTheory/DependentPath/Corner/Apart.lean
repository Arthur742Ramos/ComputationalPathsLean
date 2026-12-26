/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.PathOperations

/-!
# With functions and a universe, the calculus keeps derivations apart

* `df_derivTerm`: in the interpretation of a 2-complex where each cell has its place as its area,
  the area of the term of a derivation is the number of uses of the cells at each place.
* `derivEq_of_same₂_universe`: so if the terms of two derivations are connected, the derivations
  are equal.
* `derivations_apart_iff_universe`: this holds if and only if no two cells have the same sides.
* `hom₂EquivTwoPathGenerating`: if the cells generate all paths between base paths, then these are
  exactly the derivations, up to the laws of a 2-groupoid.  `piTwoEquivTwoPathGenerating` says it
  for the second homotopy group.

`derivations_apart_iff` and `hom₂EquivTwoPath` are the cases without a universe.  All these results
also hold in a calculus with numbers.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath TwoComplex

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v a b : X.graph.Vertex}

/-- Loops at `v` move the counts. -/
noncomputable local instance : DistribMulAction (X.Arrow v v) (X.Chain X.Cell v) where
  smul g c := shift g c
  one_smul c := (congrArg (fun f => shift f c) rfl).trans (Finsupp.ext fun k => by
    rw [Plot.shift_apply', inv_one, one_smul])
  mul_smul g h c := (shift_shift _ _ _).symm
  smul_zero g := map_zero (shift g)
  smul_add g := map_add (shift g)

theorem smul_eq (g : X.Arrow v v) (c : X.Chain X.Cell v) : g • c = shift g c := rfl

variable (X v) in
/-- The holonomies of the edges, without twists. -/
noncomputable def apD : Dat X.graph (X.Arrow v v) (X.Chain X.Cell v) where
  ho := fun e => Plot.hol v (.edge e)
  aP := 0
  aF := 0
  aC := 0
  aV := 0
  aE := 0
  hP := smul_zero
  hF := smul_zero
  hC := smul_zero
  hV := smul_zero
  hE := smul_zero

open Classical in
variable (X v) in
/-- The count of the cells between two base paths. -/
noncomputable def cellNum {a b : X.graph.Vertex} (p q : BasePath X.graph a b) : X.Chain X.Cell v :=
  if h : ∃ (_ : Nonempty (X.Arrow v a)) (c : X.Cell a b), X.left c = p ∧ X.right c = q then
    shift (DependentPath.conn h.1) (Finsupp.single ⟨_, _, h.2.choose, arr (.refl _)⟩ 1) else 0

theorem apD_hl (p : BasePath X.graph a b) :
    (lp ((apD X v).qv S p)).hl = Plot.hol v p :=
  hl_qv (Plot.hol v) (fun _ => rfl) (fun a => loopOf_refl a) Plot.hol_symm Plot.hol_trans p

theorem apD_good (num : {a b : X.graph.Vertex} → BasePath X.graph a b → BasePath X.graph a b →
    X.Chain X.Cell v) : ((apD X v).J num S).Good S X.rel :=
  Dat.good _ _ (fun {a b p q} r => by
    rw [apD_hl, apD_hl]; exact congrArg loopOf (arr_eq_iff.2 (.rel r)))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **The areas of the term of a derivation** in the two interpretations differ by the number of
uses of the cells. -/
theorem df_derivTerm (hT : ¬ S.TriangleAll) (hS : ¬ S.Sets)
    (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')
    {p q : BasePath X.graph a b} (d : Deriv X p q) (h : Nonempty (X.Arrow v a))
    (ρ : Env.{u + 1} St.one) :
    HasDf (apD X v) (cellNum X v) (fun _ _ => 0) ρ (derivTerm S d) ((apD X v).qv S p)
      ((apD X v).qv S q) (shift (DependentPath.conn h) (uses d)) := by
  induction d with
  | law k =>
      obtain ⟨m, x, hx, e⟩ := exists_ar (apD_good _) hT hS
        (derivTerm_isPath (S := S) (.law k)) ρ
      refine ⟨m, m, ⟨x, hx, e⟩, ⟨x, ?_, e⟩, by rw [uses, map_zero, sub_self]⟩
      exact Ev.changed (k := .tm) (I := (apD X v).J (cellNum X v) S) (c₀ := False)
        False.elim hx (core_lawTerm (S := S) (.ofBaseEq k))
  | @cell a b c =>
      have hc := derivTerm_isPath (S := S) (.cell c)
      obtain ⟨m, x, hx, e⟩ := exists_ar (apD_good (cellNum X v)) hT hS hc ρ
      obtain ⟨m', x', hx', e'⟩ := exists_ar (apD_good (v := v) (fun _ _ => 0)) hT hS hc ρ
      refine ⟨m, m', ⟨x, hx, e⟩, ⟨x', hx', e'⟩, ?_⟩
      have E : (lp ((apD X v).qv S (X.left c))).hl = (lp ((apD X v).qv S (X.right c))).hl := by
        rw [apD_hl, apD_hl]; exact congrArg loopOf (Deriv.cell c).arr_eq
      rw [← e, ← e', Dat.ar_rel _ _ E hx, Dat.ar_rel _ _ E hx', sub_zero, uses]
      have k : ∃ (_ : Nonempty (X.Arrow v a)) (c' : X.Cell a b), X.left c' = X.left c ∧
        X.right c' = X.right c := ⟨h, c, rfl, rfl⟩
      rw [cellNum, dif_pos k, hX _ c k.2.choose_spec.1 k.2.choose_spec.2]
  | symm d ih => rw [uses, map_neg]; exact (ih h).symm
  | trans d d' ih ih' => rw [uses, map_add]; exact (ih h).trans (ih' h)
  | @hcomp a b c p p' q q' d d' ih ih' =>
      have h' := Nonempty.next h (arr p)
      have k := ((ih h).right q).trans ((ih' h').left p')
      have t : shift (Plot.hol v p') (shift (DependentPath.conn h') (uses d')) =
          shift (DependentPath.conn h) (shift (arr p) (uses d')) :=
        (congrArg (fun g => shift (loopOf g) _) d.arr_eq.symm).trans (shift_loopOf h (arr p) h' _)
      rw [apD_hl, smul_eq, t] at k
      rw [uses, map_add]
      exact k
  | @inv a b p q d ih =>
      have h' := Nonempty.next h (arr p.symm)
      have k := (ih h').inv
      have e₁ := loopOf_symm (v := v) (arr p)
      rw [show Relations.Class.symm (arr p) = arr p.symm from rfl] at e₁
      rw [apD_hl, ← e₁, smul_eq, shift_loopOf h (arr p.symm) h'] at k
      rw [uses, map_neg]
      exact k

end Corner

open TypedPath TwoComplex Corner

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}
variable {p q : BasePath X.graph v w}

/-- **The calculus keeps derivations apart, with functions and a universe.**  If the terms of two
derivations are connected, then the derivations are equal.  The calculus has no rule for sets and
not the general triangle rule, and no two cells have the same sides.  It may also have numbers. -/
theorem derivEq_of_same₂_universe (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')
    {d e : Deriv X p q}
    (h : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)
      (derivTerm S e)) : DerivEq d e := by
  have hv := connected_self v
  have k := (df_derivTerm hA hs hX d hv (ev₀ _)).eq_of_same (apD_good _) (apD_good _) hA hs
    h (df_derivTerm hA hs hX e hv (ev₀ _))
  exact derivEq_iff_uses.2 ((Finsupp.mapDomain_injective
    (MulAction.injective (DependentPath.conn hv))) k)

/-- **The exact condition**, with functions, a universe and numbers: the calculus keeps all
derivations apart if and only if no two cells have the same sides. -/
theorem derivations_apart_iff_universe (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll) :
    (∀ {v w} {p q : BasePath X.graph v w} {d e : Deriv X p q}, Same₂ X.rel (.vertex v) (.vertex w)
      (quote S p) (quote S q) (derivTerm S d) (derivTerm S e) → DerivEq d e) ↔
    ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c' := by
  refine ⟨fun h a b c c' h₁ h₂ => ?_, fun hX _ _ _ _ _ _ => derivEq_of_same₂_universe hs hA hX⟩
  obtain ⟨e, he, ue⟩ : ∃ e : Deriv X (X.left c') (X.right c'),
      derivTerm S e = .rel (X.left c') (X.right c') ∧
        uses e = Finsupp.single ⟨a, b, c, arr (.refl _)⟩ 1 := by
    rw [← h₁, ← h₂]
    exact ⟨.cell c, rfl, rfl⟩
  have k := derivTerm_isPath (S := S) (.cell c')
  have := (h (d := e) (e := .cell c') (he ▸ ⟨_, .refl k.regular.2 k⟩)).uses_eq
  rw [ue, uses] at this
  have := (Finsupp.single_left_injective one_ne_zero this)
  cases this
  rfl

section Equivalence

variable (hS : S.Generating)
  (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')

/-- **The closed paths between two base paths are the derivations between them**, up to the laws
of a 2-groupoid, in every calculus with the rules of `Families.Generating`, with functions and
a universe or without them.  No two cells may have the same sides. -/
noncomputable def hom₂EquivTwoPathGenerating : Hom₂ X p q ≃ TwoPath S X.rel p q :=
  .ofBijective TwoPath.ofHom₂ ⟨fun d e h => by
    induction d using Hom₂.ind with | _ d =>
    induction e using Hom₂.ind with | _ e =>
    exact Hom₂.mk_eq_iff.2 (derivEq_of_same₂_universe hS.noSets hS.noTriangleAll hX
      (Quotient.exact (s := ⟨_, _⟩) h)), fun t => by
    induction t using Quotient.ind with | _ t =>
    obtain ⟨d, h⟩ := hS.exists_derivTerm t.2
    exact ⟨.mk d, Quotient.sound h⟩⟩

/-- The closed paths from the trivial path to itself are the second homotopy group. -/
noncomputable def piTwoEquivTwoPathGenerating (v : X.graph.Vertex) :
    PiTwo X v ≃ TwoPath S X.rel (.refl v) (.refl v) := hom₂EquivTwoPathGenerating hS hX

/-- Composition of paths between paths is the sum in the second homotopy group. -/
theorem piTwoEquivTwoPathGenerating_symm_trans {v : X.graph.Vertex} {s t : Tm S}
    (hs : IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t) :
    (piTwoEquivTwoPathGenerating hS hX v).symm (.mk (Tm.trans (.id .base (.vertex v) (.vertex v))
      (quote S (.refl v)) (quote S (.refl v)) (quote S (.refl v)) s t)
        (World.Has.trans₂ (Δ := .empty S X.rel) hs ht)) =
      (piTwoEquivTwoPathGenerating hS hX v).symm (.mk s hs) +
        (piTwoEquivTwoPathGenerating hS hX v).symm (.mk t ht) := by
  let e := piTwoEquivTwoPathGenerating hS hX v
  obtain ⟨d, hd⟩ := e.surjective (.mk s hs)
  obtain ⟨d', hd'⟩ := e.surjective (.mk t ht)
  refine e.symm_apply_eq.2 ?_
  rw [← hd, ← hd', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  induction d using Hom₂.ind with | _ d =>
  induction d' using Hom₂.ind with | _ d' =>
  have k : Same₂ X.rel (.vertex v) (.vertex v) _ _ (derivTerm S d) s :=
    Quotient.exact (s := ⟨_, _⟩) hd
  have k' : Same₂ X.rel (.vertex v) (.vertex v) _ _ (derivTerm S d') t :=
    Quotient.exact (s := ⟨_, _⟩) hd'
  exact (Quotient.sound (Connected.trans₂ (Δ := .empty S X.rel) k k')).symm

end Equivalence

/-- **Over the projective plane the paths from the trivial loop to itself are the integers**, also
with functions and a univalent universe. -/
noncomputable def projectivePlaneTwoPathGenerating {S : Families.{0} projectivePlane.graph}
    (hS : S.Generating) : ℤ ≃ TwoPath S projectivePlane.rel
      (.refl (G := projectivePlane.graph) ()) (.refl (G := projectivePlane.graph) ()) :=
  projectivePlanePiTwo.symm.toEquiv.trans
    (piTwoEquivTwoPathGenerating hS (fun _ _ _ _ _ _ => rfl) _)

end ComputationalPaths.DependentPath
