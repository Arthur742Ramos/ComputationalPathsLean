/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.GeneratedPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotConstant
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotPlain
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotProjective

/-!
# Moving a path along constant paths

`Tm.moved` changes the ends of a path `p` along two other paths.  If these two have constant values
in the model with spaces, then the result has the same value as `p`, up to a path
(`Plot.joined_moved`).
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath Judgement TwoComplex World

universe u w

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Paths that move along constant paths -/

/-- The path `p` between `u` and `u'`, moved along paths from `u` and `u'` to `w` and `w'`. -/
def Tm.moved (A : Ty S) (w u u' w' c c' p : Tm S) : Tm S :=
  Tm.trans A w u w' (Tm.symm A u w c) (Tm.trans A u u' w' p c')

theorem World.Has.moved {Δ : World S R} {A : Ty S} {w u u' w' c c' p : Tm S}
    (hc : Δ.Has c (.id A u w)) (hc' : Δ.Has c' (.id A u' w')) (hp : Δ.Has p (.id A u u')) :
    Δ.Has (Tm.moved A w u u' w' c c' p) (.id A w w') := hc.symm₂.trans₂ (hp.trans₂ hc')

/-- Moving along `refl` does nothing. -/
theorem connected_moved_refl {Δ : World S R} {A : Ty S} {a b p : Tm S} (hp : Δ.Has p (.id A a b)) :
    Connected R Δ.ctx (.id A a b) (Tm.moved A a a b b (.refl a) (.refl b) p) p := by
  have ha : Δ.Has a A := hp.regular.2.id_inv.2.1
  have hs := ha.refl₁.symm₂
  exact ⟨_, (hs.compL hp.runit).trans₂ ((hp.compR ha.srefl).trans₂ hp.lunit)⟩

namespace Plot

variable {X : Type w} [Inhabited X]

/-- There is a path between two terms of the interpretation. -/
def Joined (A : STy X) (p q : STm X) : Prop := ∃ z, TmOk .nil z (A.id p q)

theorem Joined.symm {A : STy X} {p q : STm X} (hA : Fib .nil A) (hp : TmOk .nil p A) :
    Joined A p q → Joined A q p := fun ⟨_, h⟩ => ⟨_, sSymm_ok hA hp h⟩

theorem Joined.trans {A : STy X} {p q r : STm X} (hA : Fib .nil A) (hp : TmOk .nil p A) :
    Joined A p q → Joined A q r → Joined A p r := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, sTrans_ok hA hp h h'⟩

theorem id_pull (A : STy X) (a b : STm X) (f : Env X → Env X) :
    (A.id a b).pull f = (A.pull f).id (fun ρ => a (f ρ)) fun ρ => b (f ρ) := rfl

variable {M : Interp G X} (hM : M.Good S R) (hU : ¬ S.Universe) (hs : ¬ S.Sets)
  (hA : ¬ S.TriangleAll) (hN : ¬ S.Numbers)
include hM hU hs hA hN

/-- Connected closed terms have connected values. -/
theorem joined_of_connected {A : Ty S} {a b : Tm S} (h : Connected R [] A a b) :
    Joined (eval M A).1 (eval M a).2 (eval M b).2 :=
  let ⟨_, h⟩ := h
  ⟨_, (sound hM hU hs hA hN h).2⟩

/-- Moving along a path with a constant value does not change the class of the value. -/
theorem joined_moved {A : Ty S} {w u u' w' c c' p : Tm S}
    (hw : Derivable R (tm [] w A)) (hw' : Derivable R (tm [] w' A))
    (hu : (eval M u).2 = (eval M w).2)
    (hc : (eval M c).2 = sRefl (eval M w).2) (hc' : (eval M c').2 = sRefl (eval M w').2)
    (hp : TmOk .nil (eval M p).2 ((eval M A).1.id (eval M w).2 (eval M w').2)) :
    Joined ((eval M A).1.id (eval M w).2 (eval M w').2) (eval M (Tm.moved A w u u' w' c c' p)).2
      (eval M p).2 := by
  have hI := Derivable.id hw.regular.2 hw hw'
  let Δ : World S R := ⟨.id A w w' :: [], .cons .nil hI⟩
  have hv : Δ.Has (.var 0) (.id A.wk w.wk w'.wk) := .var Δ.ok .zero
  obtain ⟨t, ht⟩ := connected_moved_refl hv
  have k := (sound hM hU hs hA hN ht).2
  have s : Sends (K := SCtx.nil) (K' := ctxS M (.id A w w' :: [])) fun ρ : Env X =>
      cons ((eval M p).2 ρ) ρ := Sends.cons Sends.id _ hp
  refine ⟨_, Eq.mp (congrArg (TmOk _ _) ?_) (k.pull s)⟩
  have e₁ : (eval M (.id A.wk w.wk w'.wk : Ty S)).1 =
      ((eval M A).1.id (eval M w).2 (eval M w').2).pull tl := by
    change (eval M A.wk).1.id (eval M w.wk).2 (eval M w'.wk).2 = _
    rw [wk_ty, wk_tm, wk_tm]; rfl
  have e₂ : (eval M (Tm.moved A w u u' w' c c' p)).2 = fun ρ =>
      (eval M (Tm.moved A.wk w.wk w.wk w'.wk w'.wk (.refl w.wk) (.refl w'.wk) (.var 0))).2
        (cons ((eval M p).2 ρ) ρ) := by
    simp only [Tm.moved, eval_trans, eval_symm, hu, hc, hc']
    have r : ∀ x : Tm S, (eval M (.refl x.wk : Tm S)).2 = sRefl fun ρ => (eval M x).2 (tl ρ) :=
      fun x => congrArg sRefl (wk_tm M x)
    rw [r, r, wk_ty, wk_tm]
    rfl
  rw [e₂]
  refine (id_pull _ _ _ _).trans ?_
  rw [e₁]; rfl

end Plot

end ComputationalPaths.DependentPath
