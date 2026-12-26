/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotCells

/-!
# With functions, the calculus keeps derivations apart

`derivEq_of_connected` says that the terms of two derivations are connected only if the derivations
are equal.  It is for calculi without functions.  Here is the same with functions.

* `Plot.count_derivTerm`: in the model with spaces of `PlotCells.lean`, the count of the term of a
  derivation is the number of uses of the cells.  The groupoid laws use no cells, but their squares
  are not computed here.  Instead the count is compared with the one in the interpretation where the
  relations cover nothing: the laws have the same value in both.
* `derivEq_of_same₂`: so if the terms of two derivations are connected, the derivations are equal.
* `derivations_apart_iff`: **the exact condition** is that no two cells have the same sides.  This
  is for calculi without a universe, the rule for sets and the general triangle rule, and without
  the expansion path of extensionality next to its value rule.
* `hom₂EquivTwoPath`: if the cells generate all paths between base paths (`Families.Cellular`), then
  the closed paths between two base paths are the derivations, up to the laws of a 2-groupoid.
* `piTwoEquivTwoPath`, `piTwoEquivTwoPath_symm_trans`: the closed paths from the trivial path to
  itself are the second homotopy group.  For the projective plane they are the integers
  (`projectivePlaneTwoPath`).

`twoPathEquiv` in `GeneratedPaths.lean` is the case without functions, with an algebraic model.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

namespace Plot

variable {v a b : X.graph.Vertex}

variable (X v) in
/-- The places that the cells between two base paths have. -/
def cellTurns : Turns X v := fun {a _} p q => {k | ∃ (h : Nonempty (X.Arrow v a)) (c : X.Cell a _),
  X.left c = p ∧ X.right c = q ∧ k = At.move (conn h) ⟨_, _, c, arr (.refl _)⟩}

variable (X v) in
/-- No places. -/
def noTurns : Turns X v := fun _ _ => ∅

/-- **The count of the term of a derivation**, compared with the count in the interpretation without
the cells: it is the number of uses of the cells. -/
theorem count_derivTerm (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hN : ¬ S.Numbers) (hη : S.Functions → S.ExtBeta → ¬ S.ExtEta)
    (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')
    {p q : BasePath X.graph a b} (d : Deriv X p q) (h : Nonempty (X.Arrow v a)) :
    ∃ n n', HasCount (cellTurns X v) p q (derivTerm S d) n ∧
      HasCount (noTurns X v) p q (derivTerm S d) n' ∧
      ∀ k, n k - n' k = 2 * Real.pi * Complex.I * (shift (conn h) (uses d) k : ℤ) := by
  classical
  induction d with
  | law k =>
      obtain ⟨n, hn⟩ := exists_hasCount hU hs hA hN hη (t := noTurns X v) (arr_law k)
        (derivTerm_isPath (S := S) (.law k))
      refine ⟨n, n, ?_, hn, fun k => by simp [uses]⟩
      obtain ⟨g, hg, c⟩ := hn
      refine ⟨g, Eq.trans ?_ hg, c⟩
      exact congrArg (fun m : Sem _ => m.2 (env₀ X v)) (eval_changed (cellInterp (noTurns X v))
        (rel := (cellInterp (cellTurns X v)).rel) (fun _ _ x => x) (fun _ _ x => x) (c₀ := False)
        False.elim (plain_lawTerm (S := S) (.ofBaseEq k)))
  | @cell a b c =>
      refine ⟨_, _, hasCount_rel (Deriv.cell c).arr_eq, hasCount_rel (Deriv.cell c).arr_eq,
        fun k => ?_⟩
      have e : k ∈ cellTurns X v (X.left c) (X.right c) ↔
          At.move (conn h) ⟨_, _, c, arr (.refl _)⟩ = k := by
        constructor
        · rintro ⟨_, c', h₁, h₂, rfl⟩
          rw [hX c' c h₁ h₂]
        · rintro rfl
          exact ⟨h, c, rfl, rfl, rfl⟩
      have z : k ∉ noTurns X v (X.left c) (X.right c) := Set.notMem_empty k
      rw [if_neg z, uses, shift_single, Finsupp.single_apply]
      simp only [e]
      split_ifs <;> simp
  | symm d ih =>
      obtain ⟨n, n', hn, hn', e⟩ := ih h
      refine ⟨_, _, hn.symm d.arr_eq, hn'.symm d.arr_eq, fun k => ?_⟩
      rw [uses, map_neg, Finsupp.neg_apply, Int.cast_neg, mul_neg, ← e]
      ring
  | trans d d' ih ih' =>
      obtain ⟨n, n', hn, hn', e⟩ := ih h
      obtain ⟨m, m', hm, hm', e'⟩ := ih' h
      refine ⟨_, _, hn.trans hm d.arr_eq, hn'.trans hm' d.arr_eq, fun k => ?_⟩
      rw [uses, map_add, Finsupp.add_apply, Int.cast_add, mul_add, ← e, ← e']
      ring
  | @hcomp a b c p p' q q' d d' ih ih' =>
      have h' := Nonempty.next h (arr p)
      obtain ⟨n, n', hn, hn', e⟩ := ih h
      obtain ⟨m, m', hm, hm', e'⟩ := ih' h'
      have E : arr (p.trans q) = arr (p'.trans q) := (Deriv.hcomp d (.law (.rfl q))).arr_eq
      refine ⟨_, _, (hn.right d.arr_eq q).trans (hm.left d'.arr_eq p') E,
        (hn'.right d.arr_eq q).trans (hm'.left d'.arr_eq p') E, fun k => ?_⟩
      rw [uses, map_add, Finsupp.add_apply, Int.cast_add, mul_add, ← e, ← shift_loopOf h (arr p) h',
        shift_apply', ← e', d.arr_eq]
      ring
  | @inv a b p q d ih =>
      have h' := Nonempty.next h (arr p.symm)
      obtain ⟨n, n', hn, hn', e⟩ := ih h'
      refine ⟨_, _, hn.inv d.arr_eq, hn'.inv d.arr_eq, fun k => ?_⟩
      have e₁ := loopOf_symm (v := v) (arr p)
      rw [show Relations.Class.symm (arr p) = arr p.symm from rfl] at e₁
      rw [uses, map_neg, Finsupp.neg_apply, Int.cast_neg, mul_neg, ← shift_loopOf h (arr p.symm) h',
        shift_apply', e₁, inv_inv, ← e]
      ring

end Plot

variable {v w : X.graph.Vertex} {p q : BasePath X.graph v w}

/-- **The calculus keeps derivations apart, with functions too.**  If the terms of two derivations
are connected, then the derivations are equal.  The calculus has no universe, no rule for sets and
not the general triangle rule, nor the expansion path of extensionality next to its value rule, and
no two cells have the same sides. -/
theorem derivEq_of_same₂ (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hN : ¬ S.Numbers) (hη : S.Functions → S.ExtBeta → ¬ S.ExtEta)
    (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')
    {d e : Deriv X p q}
    (h : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)
      (derivTerm S e)) : DerivEq d e := by
  have hv := connected_self v
  obtain ⟨n, n', hn, hn', k⟩ := Plot.count_derivTerm hU hs hA hN hη hX d hv
  obtain ⟨m, m', hm, hm', k'⟩ := Plot.count_derivTerm hU hs hA hN hη hX e hv
  have e₁ := hn.eq_of_same hU hs hA hN hη hm d.arr_eq h
  have e₂ := hn'.eq_of_same hU hs hA hN hη hm' d.arr_eq h
  refine derivEq_iff_uses.2 ?_
  have : shift (conn hv) (uses d) = shift (conn hv) (uses e) := Finsupp.ext fun i => by
    have := (k i).symm.trans (Eq.trans (by rw [e₁, e₂]) (k' i))
    exact Int.cast_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero this)
  exact (Finsupp.mapDomain_injective (MulAction.injective (conn hv))) this

/-- **The exact condition**: the calculus keeps all derivations apart if and only if no two cells
have the same sides.  This is for calculi without the expansion path next to its value rule;
`Corner/Apart.lean` has the case with it. -/
theorem derivations_apart_iff (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hN : ¬ S.Numbers) (hη : S.Functions → S.ExtBeta → ¬ S.ExtEta) :
    (∀ {v w} {p q : BasePath X.graph v w} {d e : Deriv X p q}, Same₂ X.rel (.vertex v) (.vertex w)
      (quote S p) (quote S q) (derivTerm S d) (derivTerm S e) → DerivEq d e) ↔
    ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c' := by
  refine ⟨fun h a b c c' h₁ h₂ => ?_, fun hX _ _ _ _ _ _ =>
    derivEq_of_same₂ hU hs hA hN hη hX⟩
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

theorem TwoPath.ofHom₂_injective (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hN : ¬ S.Numbers) (hη : S.Functions → S.ExtBeta → ¬ S.ExtEta)
    (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c') :
    Function.Injective (TwoPath.ofHom₂ : Hom₂ X p q → TwoPath S X.rel p q) := fun d e h => by
  induction d using Hom₂.ind with | _ d =>
  induction e using Hom₂.ind with | _ e =>
  exact Hom₂.mk_eq_iff.2 (derivEq_of_same₂ hU hs hA hN hη hX (Quotient.exact (s := ⟨_, _⟩) h))

section Equivalence

variable (hS : S.Cellular)
  (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')

/-- **The closed paths between two base paths are the derivations between them**, up to the laws
of a 2-groupoid, in every calculus for which the cells generate them, with functions or without.  No
two cells may have the same sides. -/
noncomputable def hom₂EquivTwoPath : Hom₂ X p q ≃ TwoPath S X.rel p q :=
  .ofBijective TwoPath.ofHom₂ ⟨TwoPath.ofHom₂_injective hS.noUniverse hS.noSets hS.noTriangleAll
    hS.noNumbers hS.noExtEta hX, TwoPath.ofHom₂_surjective hS⟩

/-- The closed paths from the trivial path to itself are the second homotopy group, with functions
too. -/
noncomputable def piTwoEquivTwoPath (v : X.graph.Vertex) :
    PiTwo X v ≃ TwoPath S X.rel (.refl v) (.refl v) := hom₂EquivTwoPath hS hX

/-- Composition of paths between paths is the sum in the second homotopy group. -/
theorem piTwoEquivTwoPath_symm_trans {s t : Tm S}
    (hs : IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t) :
    (piTwoEquivTwoPath hS hX v).symm (.mk (Tm.trans (.id .base (.vertex v) (.vertex v))
      (quote S (.refl v)) (quote S (.refl v)) (quote S (.refl v)) s t)
        (World.Has.trans₂ (Δ := .empty S X.rel) hs ht)) =
      (piTwoEquivTwoPath hS hX v).symm (.mk s hs) +
        (piTwoEquivTwoPath hS hX v).symm (.mk t ht) := by
  let e := piTwoEquivTwoPath hS hX v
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
  obtain ⟨hA, hq, -⟩ := hs.regular.2.id_inv
  exact (Quotient.sound (Connected.trans_congr .nil hA hq hq hq (derivTerm_isPath d) hs
    (derivTerm_isPath d') ht k k')).symm

end Equivalence

/-- **Over the projective plane the paths from the trivial loop to itself are the integers**, in
every calculus for which the cells generate them, with functions or without. -/
noncomputable def projectivePlaneTwoPath {S : Families.{0} projectivePlane.graph}
    (hS : S.Cellular) : ℤ ≃ TwoPath S projectivePlane.rel
      (.refl (G := projectivePlane.graph) ()) (.refl (G := projectivePlane.graph) ()) :=
  projectivePlanePiTwo.symm.toEquiv.trans (piTwoEquivTwoPath hS (fun _ _ _ _ _ _ => rfl) _)

end ComputationalPaths.DependentPath
