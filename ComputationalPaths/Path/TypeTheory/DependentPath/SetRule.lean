/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.FamilyLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoopsFunctions
import ComputationalPaths.Path.TypeTheory.DependentPath.Univalence

/-!
# The rule that types with a code are sets

Without a further rule, paths between paths are not unique (`PathsBetweenPaths.lean`), and the
points of a family can have loops (`FamilyLoops.lean`), although the groupoid model reads
families as sets.  A calculus whose families have `Sets` has the rule `Derivable.isSet`: any two
paths `p` and `q` between the same points of a type with a code are connected.  This file says
what the rule does.

* `Families.Coherent.presented_groupoid`: in a coherent calculus with this rule, the closed paths
  between vertices are the base paths, two base paths are connected exactly when the relations
  identify them, and **paths between paths are unique**.  So the closed terms describe the
  presented groupoid completely, with nothing above the paths between paths.
* `Connected.two_path`: paths between paths are unique in every context and in every type in which
  the universe does not occur.
* `Families.coherent_all`: this covers the calculus with all optional rules.  So the rule removes
  the loops of families and identifies no loops of the base.
* `family_loop_trivial`: the loops of `FamilyLoops.lean` are trivial here.
* `Connected.univ_two_path`: the universe has no code, so the rule does not speak about its
  paths.  With functions, paths between paths of codes are unique as well, because a path of codes
  is determined by its transport function.

The rule also replaces the value rule for extensionality in the proof of univalence
(`univ_connected_iff`), because it makes all families of paths in a type with a code agree.

The rule holds in the groupoid model (`Derivable.sound`), and it is a new rule: without it
the calculi without functions and universe do not prove what it says (`rel_not_connected_refl`,
`liftLoop_not_refl`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ : Ctx S} {A : Ty S}
  {a b p q s t x y : Tm S}

/-- The same families, for the calculus where types with a code are sets. -/
def Families.withSets (S : Families.{u} G) : Families.{u} G := { S with Sets := True }

theorem Families.withSets_sets (S : Families.{u} G) : S.withSets.Sets := trivial

/-- **All optional rules can be on together** without new loops. -/
theorem Families.coherent_all (S : Families.{u} G) :
    S.withTriangle.withFunctions.withExtBeta.withUniverse.withSets.Coherent :=
  ⟨trivial, fun _ => trivial⟩

/-! ## Types with a code -/

/-- **Two paths between the same points of a type with a code are connected**, in every
context. -/
theorem Connected.of_sets (hT : S.Sets) (hc : A.HasCode) (hp : Derivable R (tm Γ p (.id A a b)))
    (hq : Derivable R (tm Γ q (.id A a b))) : Connected R Γ (.id A a b) p q :=
  ⟨_, .isSet hT hc hp.regular.2.id_inv.1 hp hq⟩

/-- **Paths between paths are unique.**  Two paths between the same paths are connected, in every
type in which the universe does not occur, such as the base. -/
theorem Connected.two_path (hT : S.Sets) (hA : A.IsSmall)
    (hs : Derivable R (tm Γ s (.id (.id A a b) p q)))
    (ht : Derivable R (tm Γ t (.id (.id A a b) p q))) :
    Connected R Γ (.id (.id A a b) p q) s t := .of_sets hT hA hs ht

/-- There is at most one closed path between two base paths, up to connection, and there is one
exactly when the relations identify them. -/
theorem TwoPath.subsingleton_and_nonempty_iff (hT : S.Sets) {v w : G.Vertex}
    {p q : BasePath G v w} :
    Subsingleton (TwoPath S R p q) ∧ (Nonempty (TwoPath S R p q) ↔ BaseEqR R p q) := by
  refine ⟨⟨fun s t => ?_⟩, TwoPath.nonempty_iff⟩
  induction s using Quotient.inductionOn with
  | h s =>
    induction t using Quotient.inductionOn with
    | h t => exact Quotient.sound (Connected.two_path hT trivial s.2 t.2)

/-- **The calculus describes the presented groupoid.**  Closed paths between vertices are
connected to base paths, two base paths are connected exactly when the relations identify them,
and any two closed paths between the same paths are connected. -/
theorem Families.Coherent.presented_groupoid (hS : S.Coherent) (hT : S.Sets) (v w : G.Vertex) :
    (∀ t, Derivable R (tm [] t (.id .base (.vertex v) (.vertex w))) → ∃ p : BasePath G v w,
      Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p)) ∧
    (∀ p q : BasePath G v w,
      Connected R [] (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) ↔
        BaseEqR R p q) ∧
    ∀ p q s t : Tm S, Derivable R (tm [] s (.id (.id .base (.vertex v) (.vertex w)) p q)) →
      Derivable R (tm [] t (.id (.id .base (.vertex v) (.vertex w)) p q)) →
      Connected R [] (.id (.id .base (.vertex v) (.vertex w)) p q) s t :=
  ⟨fun _ h => hS.exists_connected_quote h, fun _ _ => connected_quote_iff,
    fun _ _ _ _ hs ht => .two_path hT trivial hs ht⟩

/-- Every loop at a point of a family is trivial, in every context. -/
theorem family_loop_trivial (hT : S.Sets) {F : S.Sym}
    (hp : Derivable R (tm Γ p (.id (.fam F a) x x))) :
    Connected R Γ (.id (.fam F a) x x) p (.refl x) :=
  .of_sets hT trivial hp (.refl hp.regular.2.id_inv.1 hp.regular.2.id_inv.2.1)

/-! ## Paths between paths of codes -/

namespace World

variable {Δ : World S R}

/-- The path between transport functions that a path between paths of codes gives. -/
private def onFn (a b p q s : Tm S) : Tm S :=
  Tm.map (Ty.arr (.el a) (.el b)) (Tm.transportFn a.wk.wk b.wk.wk (.var 1)) p q s

private theorem Has.onFn (hU : S.Universe) (hF : S.Functions)
    (hs : Δ.Has s (.id (.id .univ a b) p q)) :
    Δ.Has (onFn a b p q s) (.id (Ty.arr (.el a) (.el b)) (Tm.transportFn a b p)
      (Tm.transportFn a b q)) := by
  obtain ⟨hT, hp, hq⟩ := hs.regular.2.id_inv
  have hv : (Δ.path hp).Has (.var 1) (.id .univ a.wk.wk b.wk.wk) := Hom.end_ok hp
  have hu := Has.transportFn hU hF hv
  have e : (Ty.arr (.el a) (.el b) : Ty S).wk.wk = Ty.arr (.el a.wk.wk) (.el b.wk.wk) :=
    Ty.arr_wk₂ _ _
  have := Derivable.map Δ.ok hT (Has.transportFn hU hF hp).regular.2 hp hq hs (e ▸ hu)
  simp only [Tm.transportFn_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] at this
  exact this

private theorem onFn_subst (a b p q s : Tm S) (σ : Nat → Tm S) : (onFn a b p q s).subst σ =
    onFn (a.subst σ) (b.subst σ) (p.subst σ) (q.subst σ) (s.subst σ) := by
  simp only [onFn, Tm.map_subst, Ty.arr_subst, Exp.subst, Tm.transportFn_subst, wk_subst_lift]; rfl

/-- What `θ` gives for the end `q` and the path `h`. -/
private def fill (θ q h : Tm S) (σ : Nat → Tm S) : Tm S := θ.subst (cons h (cons q σ))

private theorem fill_subst (θ q h : Tm S) (σ τ : Nat → Tm S) : (fill θ q h σ).subst τ =
    fill θ (q.subst τ) (h.subst τ) fun i => (σ i).subst τ := by
  rw [fill, Exp.subst_subst, fill]
  congr 1; funext i
  match i with
  | 0 | 1 | _ + 2 => rfl

/-- The world with one more path `q'` from `a` to `b`, and a path from the transport function of
`p` to the one of `q'`. -/
private theorem exists_decode (hT : S.Sets) (hU : S.Universe) (hF : S.Functions)
    (hp : Δ.Has p (.id .univ a b)) : ∃ (W : World S R) (θ : Tm S),
      W.ctx = .id (Ty.arr (.el a.wk) (.el b.wk)) (Tm.transportFn a.wk b.wk p.wk)
        (Tm.transportFn a.wk b.wk (.var 0)) :: .id .univ a b :: Δ.ctx ∧
      W.Has θ (.id (.id .univ a.wk.wk b.wk.wk) p.wk.wk (.var 1)) := by
  have hV := hp.regular.2
  have h₁ := Has.more hp hV
  have hv := more_var hV
  have hI : Derivable R (ty (Δ.more hV).ctx (.id (Ty.arr (.el a.wk) (.el b.wk))
      (Tm.transportFn a.wk b.wk p.wk) (Tm.transportFn a.wk b.wk (.var 0)))) :=
    .id (Has.transportFn hU hF h₁).regular.2 (Has.transportFn hU hF h₁) (Has.transportFn hU hF hv)
  let W := (Δ.more hV).more hI
  have w₁ : W.Has p.wk.wk (.id .univ a.wk.wk b.wk.wk) := Has.more h₁ hI
  have w₂ : W.Has (.var 1) (.id .univ a.wk.wk b.wk.wk) := Has.more hv hI
  have w₃ : W.Has (.var 0) (.id (Ty.arr (.el a.wk.wk) (.el b.wk.wk))
      (Tm.transportFn a.wk.wk b.wk.wk p.wk.wk) (Tm.transportFn a.wk.wk b.wk.wk (.var 1))) := by
    have := more_var hI
    change W.Has _ (.id (Ty.arr (.el a.wk) (.el b.wk)).wk (Tm.transportFn a.wk b.wk p.wk).wk
      (Tm.transportFn a.wk b.wk (.var 0)).wk) at this
    rwa [Ty.arr_wk, transportFn_wk hU h₁.regular.2.id_inv.2.1,
      transportFn_wk hU h₁.regular.2.id_inv.2.1] at this
  obtain ⟨θ, hθ⟩ := connected_of_transportFn hU hF (.inr hT) w₁ w₂ ⟨_, w₃⟩
  exact ⟨W, θ, rfl, hθ⟩

end World

/-- **Any two paths between paths of codes are connected**, if types with a code are sets and
the calculus has functions. -/
theorem Connected.univ_two_path (hT : S.Sets) (hU : S.Universe) (hF : S.Functions)
    (hs : Derivable R (tm Γ s (.id (.id .univ a b) p q)))
    (ht : Derivable R (tm Γ t (.id (.id .univ a b) p q))) :
    Connected R Γ (.id (.id .univ a b) p q) s t := by
  let Δ : World S R := ⟨Γ, hs.regular.1⟩
  have hs' : Δ.Has s (.id (.id .univ a b) p q) := hs
  have ht' : Δ.Has t (.id (.id .univ a b) p q) := ht
  obtain ⟨hI, hp, hq⟩ := hs'.regular.2.id_inv
  obtain ⟨W, θ, hW, hθ⟩ := exists_decode hT hU hF hp
  have decode : ∀ {Δ' : World S R} (ρ : Hom Δ' Δ) {q' h : Tm S},
      Δ'.Has q' (.id .univ (a.subst ρ.sub) (b.subst ρ.sub)) →
      Δ'.Has h (.id (Ty.arr (.el (a.subst ρ.sub)) (.el (b.subst ρ.sub)))
        (Tm.transportFn (a.subst ρ.sub) (b.subst ρ.sub) (p.subst ρ.sub))
        (Tm.transportFn (a.subst ρ.sub) (b.subst ρ.sub) q')) →
      Δ'.Has (fill θ q' h ρ.sub)
        (.id (.id .univ (a.subst ρ.sub) (b.subst ρ.sub)) (p.subst ρ.sub) q') := by
    intro Δ' ρ q' h hq' hh
    have ok : SubOk R W.ctx Δ'.ctx (cons h (cons q' ρ.sub)) := by
      rw [hW]
      refine (ρ.ok.cons (A := .id .univ a b) hq').cons ?_
      simpa only [Exp.subst, Ty.arr_subst, Tm.transportFn_subst, wk_subst_cons, cons_zero] using hh
    have := hθ.subStable _ _ Δ'.ok ok
    simp only [Exp.subst, wk_subst_cons, cons_zero, cons_succ] at this
    exact this
  have at₀ : ∀ {q' h : Tm S}, Δ.Has q' (.id .univ a b) →
      Δ.Has h (.id (Ty.arr (.el a) (.el b)) (Tm.transportFn a b p) (Tm.transportFn a b q')) →
      Δ.Has (fill θ q' h .var) (.id (.id .univ a b) p q') := by
    intro q' h hq' hh
    have := decode (.id Δ) (q' := q') (h := h)
    simp only [Hom.id, Exp.subst_var] at this
    exact this hq' hh
  -- every path is given by its transport functions
  have back : ∀ {s : Tm S}, Δ.Has s (.id (.id .univ a b) p q) →
      Connected R Δ.ctx (.id (.id .univ a b) p q)
        (Tm.trans (.id .univ a b) p p q
          (Tm.symm (.id .univ a b) p p (fill θ p (onFn a b p p (.refl p)) .var))
          (fill θ q (onFn a b p q s) .var)) s := by
    intro s hs
    have hr : Δ.Has (.refl p) (.id (.id .univ a b) p p) := .refl hI hp
    have h₀ := at₀ hp (Has.onFn hU hF hr)
    have hv := Hom.path_ok hp
    have hF' := decode (.back hp) (q' := .var 1)
      (h := onFn a.wk.wk b.wk.wk p.wk.wk (.var 1) (.var 0))
      (by simp only [Hom.subst_back]; exact Hom.end_ok hp)
      (by simpa only [Hom.subst_back] using Has.onFn hU hF hv)
    simp only [Hom.subst_back] at hF'
    have := Connected.along hs hp ((Has.wk₂ (Has.symm₂ h₀) hp).trans₂ hF') hv (by
      simp only [Tm.trans_subst, Exp.subst, Exp.wk_wk_inst₂, fill_subst, onFn_subst, inst₂_one,
        inst₂_zero]
      exact .symm_trans₂ h₀)
    simp only [Tm.trans_subst, Exp.subst, Exp.wk_wk_inst₂, fill_subst, onFn_subst, inst₂_one,
      inst₂_zero] at this
    exact this
  have same : Connected R Δ.ctx (.id (.id .univ a b) p q) (fill θ q (onFn a b p q s) .var)
      (fill θ q (onFn a b p q t) .var) := by
    have h₁ := Has.onFn hU hF hs'
    have h₂ := Has.onFn hU hF ht'
    obtain ⟨r, hr⟩ := Connected.of_sets hT (A := Ty.arr (.el a) (.el b)) (by rw [Ty.arr]; trivial)
      h₁ h₂
    have hv := Hom.path_ok h₁
    have hF' := decode (.back h₁) (q' := q.wk.wk) (h := .var 1)
      (by simp only [Hom.subst_back]; exact Has.wk₂ hq h₁)
      (by
        have := Hom.end_ok h₁
        rw [← Hom.subst_back _ h₁] at this
        rw [← Hom.subst_back q h₁]
        simpa only [Exp.subst, Ty.arr_subst, Tm.transportFn_subst] using this)
    simp only [Hom.subst_back] at hF'
    have := Connected.along hr h₁ (Has.wk₂ (at₀ hq h₁) h₁) hF' (by
      simp only [Exp.subst, Exp.wk_wk_inst₂, fill_subst, inst₂_one]
      exact .self (at₀ hq h₁))
    simp only [Exp.subst, Exp.wk_wk_inst₂, fill_subst, inst₂_one] at this
    exact this
  exact (back hs').flip.then ((Connected.trans₂ (.self (Has.symm₂ (at₀ hp (Has.onFn hU hF
    (.refl hI hp))))) same).then (back ht'))

end ComputationalPaths.DependentPath
