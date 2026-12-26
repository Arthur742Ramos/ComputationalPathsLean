/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotLoops

/-!
# With functions, a value rule for extensionality is needed

`exists_connected_derivTerm` says that the cells of a 2-complex generate all paths between base
paths, for a calculus with the triangle rule for pairs and, if it has functions, one of the
two value rules for extensionality, `fnExtBeta` or `fnExtRefl`.  This file shows that both kinds of
rule are needed.

* `Plot.extSquare v`: extensionality for the constant path between the function `x ↦ refl v` and
  itself, evaluated at `v` and moved to `refl v`.
* `Plot.etaSquare v`: the first component of the eta step of the pair `(refl v, v)`, moved to
  `refl v`.
* `Plot.not_generated`: the model with spaces shows that no derivation gives these paths.  Take the
  infinite projective space for the base, one point for all vertices and constant paths for all
  edges and relations.  Without the rule in question extensionality, or the eta step, may be twisted
  by a square that is not contractible.  Derivations do not use these steps, so their values do not
  see the twist.
* `cells_generate_iff_coherent`: **the exact condition.**  In a calculus without universe, rule for
  sets and `TriangleAll`, over a 2-complex with a vertex, the cells generate all paths between base
  paths if and only if the calculus is `Coherent`.  Here a calculus with functions has at most one
  of the two value rules, and no expansion path next to `fnExtBeta`; `Corner/Exact.lean` has the
  other cases.

`cells_generate_iff` in `NoTriangle.lean` is the case without functions.  It also covers
`TriangleAll`, which the model with spaces does not.
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath Judgement TwoComplex World

universe u w

namespace Plot

/-! ## The interpretation in the projective space -/

/-- A twist: continuous, and trivial on the boundary of the square. -/
structure IsTwist (tw : I → I → Proj → Proj) : Prop where
  /-- It sends continuous families to continuous families. -/
  pl : ∀ {P : Type} [TopologicalSpace P] {r s : P → I} {f : P → Proj}, Continuous r →
    Continuous s → projSpace.Pl f → projSpace.Pl fun p => tw (r p) (s p) (f p)
  /-- It is trivial on the boundary. -/
  side : ∀ r s x, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → tw r s x = x

theorem isTwist_id : IsTwist fun _ _ x => x := ⟨fun _ _ h => h, fun _ _ _ _ => rfl⟩

theorem isTwist_turnAt : IsTwist turnAt :=
  ⟨fun hr hs ⟨_, h⟩ => ⟨_, h.turnAt hr hs⟩, turnAt_side⟩

/-- All vertices are one point and all edges and relations are constant.  Only the twists are
left. -/
noncomputable def lineInterp (G : Graph.{u}) (tP tF : I → I → Proj → Proj) : Interp G Proj where
  space := projSpace
  vertex _ := default
  edge _ _ := default
  rel _ _ _ _ := default
  twP := tP
  twF := tF

/-- The constant path at the point. -/
noncomputable def still : V Proj := (V.dot default).refl

/-- The loops at the point. -/
noncomputable def loopTy : STy Proj :=
  (STy.base projSpace).id (fun _ => .dot default) fun _ => .dot default

/-- The paths from the constant loop to itself. -/
noncomputable def squareTy : STy Proj := loopTy.id (fun _ => still) fun _ => still

/-- The twist of the constant square. -/
noncomputable def square (tw : I → I → Proj → Proj) : V Proj :=
  .path (.path .dots) fun r => .path .dots fun s => .dot (tw r s default)

theorem square_at (tw : I → I → Proj → Proj) (r : I) :
    (square tw).at r = .path .dots fun s => .dot (tw r s default) := V.at_path rfl

theorem square_at₂ (tw : I → I → Proj → Proj) (r s : I) :
    ((square tw).at r).at s = .dot (tw r s default) := by rw [square_at]; exact V.at_path rfl

theorem still_eq : (V.path .dots fun _ => V.dot (default : Proj)) = still :=
  refl_eq (Y := .base projSpace) rfl fun _ => rfl

theorem dot_ok : TmOk .nil (fun _ => V.dot default) (.base projSpace) :=
  ⟨fun _ => ⟨fun _ => rfl, by simpa using projSpace.const _⟩⟩

theorem still_ok : TmOk .nil (fun _ => still) loopTy := sRefl_ok .base dot_ok

theorem fib_loopTy : Fib .nil loopTy := .id .base dot_ok dot_ok

theorem fib_squareTy : Fib .nil squareTy := .id fib_loopTy still_ok still_ok

theorem square_ok {tw : I → I → Proj → Proj} (h : IsTwist tw) :
    TmOk .nil (fun _ => square tw) squareTy := by
  refine ⟨fun {P _ ρ} _ => ⟨fun _ => rfl, ⟨fun z => ?_, ⟨fun z => ?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩,
    fun p => ⟨?_, ?_⟩⟩⟩
  · exact congrArg Sigma.fst (square_at tw z.2)
  · exact congrArg Sigma.fst (square_at₂ tw z.1.2 z.2)
  · refine Eq.mp (congrArg _ (funext fun z => ?_)) (h.pl (r := fun z : (P × I) × I => z.1.2)
      (s := fun z => z.2) (by fun_prop) (by fun_prop) (projSpace.const default))
    exact (V.pt_dot _).symm.trans (congrArg V.pt (square_at₂ tw z.1.2 z.2)).symm
  · exact (square_at₂ _ _ _).trans (congrArg V.dot (h.side _ _ _ (by simp)))
  · exact (square_at₂ _ _ _).trans (congrArg V.dot (h.side _ _ _ (by simp)))
  · rw [square_at, ← still_eq]
    exact congrArg (V.path _) (funext fun s => congrArg V.dot (h.side _ _ _ (by simp)))
  · rw [square_at, ← still_eq]
    exact congrArg (V.path _) (funext fun s => congrArg V.dot (h.side _ _ _ (by simp)))

/-- The twisted square is not connected to the constant one. -/
theorem square_not_joined :
    ¬ Joined squareTy (fun _ => square turnAt) fun _ => square fun _ _ x => x := by
  rintro ⟨z, hz⟩
  have h := hz.pl (ρ := fun _ : Unit => fun _ => .star) trivial
  let g : I × I × I → ((Unit × I) × I) × I := fun y => ((((), y.1), y.2.1), y.2.2)
  refine turnAt_not_contractible (projSpace.comp h.2.1.2.1.2.1.2 (g := g) (by fun_prop))
    (fun r s => ?_) (fun r s => ?_) fun u r s hs => ?_
  · change V.pt (V.at (V.at (V.at _ 0) r) s) = _
    rw [(h.2.2 ()).1, square_at₂]; exact V.pt_dot _
  · change V.pt (V.at (V.at (V.at _ 1) r) s) = _
    rw [(h.2.2 ()).2, square_at₂]; exact V.pt_dot _
  · have k := h.2.1.2.2 ((), u)
    have k' := h.2.1.2.1.2.2 (((), u), r)
    change V.pt (V.at (V.at (V.at _ u) r) s) = _
    rcases hs with rfl | rfl | rfl | rfl
    · exact (congrArg (fun v => (V.at v s).pt) k.1).trans (V.pt_dot _)
    · exact (congrArg (fun v => (V.at v s).pt) k.2).trans (V.pt_dot _)
    · exact (congrArg V.pt k'.1).trans (V.pt_dot _)
    · exact (congrArg V.pt k'.2).trans (V.pt_dot _)

/-- The path that `Tm.map` computes to is connected to the square. -/
theorem joined_square {tw : I → I → Proj → Proj} (h : IsTwist tw) {q : STm Proj}
    (hq : ∀ ρ, q ρ = .path loopTy.sh fun τ => loopTy.T (fun _ => ρ) (dip τ) 1
      ((square tw).at (late τ))) : Joined squareTy q fun _ => square tw := by
  refine ⟨fun ρ => .unmap loopTy ρ (square tw).at, ⟨fun {P _ ρ} hρ => ?_⟩⟩
  have k := (square_ok h).pl hρ
  exact unmap_ok fib_loopTy hρ (e := fun _ => (square tw).at) k.2.1 (fun p => (k.2.2 p).1)
    (fun p => (k.2.2 p).2) (fun p => hq _) fun p => (V.path_at (k.1 p)).symm

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

theorem lineInterp_good {tP tF : I → I → Proj → Proj} (hP : IsTwist tP) (hF : IsTwist tF)
    (eP : S.Triangle → ∀ r s x, tP r s x = x)
    (eF : S.ExtBeta ∨ S.ExtRefl → ∀ r s x, tF r s x = x) :
    (lineInterp G tP tF).Good S R where
  edge_pl _ := projSpace.const _
  edge_zero _ := rfl
  edge_one _ := rfl
  rel {v w p q} K _ := by
    have e : ∀ p : BasePath G v w, (eval (lineInterp G tP tF) (quote S p)).2 = fun _ => still :=
      fun p => funext fun ρ => eval_quote_const (fun _ => rfl) (fun _ _ => rfl) p ρ
    change TmOk K _ (loopTy.id _ _)
    rw [e, e]
    exact ⟨fun _ => (square_ok isTwist_id).pl trivial⟩
  twP_pl := hP.pl
  twP_side := hP.side
  twF_pl := hF.pl
  twF_side := hF.side
  twP_eq := eP
  twF_eq := eF

/-! ## The two closed paths -/

/-- The type of the loops at a vertex. -/
abbrev loops (S : Families.{u} G) (v : G.Vertex) : Ty S := Coef.pathTy S v v

/-- The function that is `refl v` everywhere. -/
abbrev reflFn (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .lam .base (loops S v) (.refl (.vertex v))

/-- The constant paths from the values of `reflFn` to themselves. -/
abbrev reflPaths (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .lam .base (.id (loops S v) (.app (reflFn S v) (.var 0)) (.app (reflFn S v) (.var 0)))
    (.refl (.app (reflFn S v) (.var 0)))

/-- The value of the path that extensionality gives between `reflFn` and itself. -/
abbrev extSquareAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.valueAt (loops S v) (reflFn S v) (reflFn S v)
    (.fnExt .base (loops S v) (reflFn S v) (reflFn S v) (reflPaths S v)) (.vertex v)

/-- A closed path from `refl v` to itself that uses extensionality. -/
def extSquare (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.moved (loops S v) (.refl (.vertex v)) (.app (reflFn S v) (.vertex v))
    (.app (reflFn S v) (.vertex v)) (.refl (.vertex v)) (.lamBeta (.refl (.vertex v)) (.vertex v))
    (.lamBeta (.refl (.vertex v)) (.vertex v)) (extSquareAt S v)

section Ext

variable (hF : S.Functions) (v : G.Vertex)
include hF

theorem reflFn_ok {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) :
    Derivable R (tm Γ (reflFn S v) (.pi .base (loops S v))) := by
  have hc := hΓ.cons (.base hΓ)
  have hv := Derivable.vertex v hc
  exact .lam hF (.base hΓ) (.id (.base hc) hv hv) (.refl (.base hc) hv)

theorem lamBeta_ok : Derivable R (tm [] (.lamBeta (.refl (.vertex v)) (.vertex v))
    (.id (loops S v) (.app (reflFn S v) (.vertex v)) (.refl (.vertex v)))) := by
  have hc := Derivable.nil.cons (.base (R := R) (S := S) .nil)
  have hv := Derivable.vertex v hc
  exact .lamBeta (B := loops S v) hF (.base .nil) (.id (.base hc) hv hv) (.refl (.base hc) hv)
    (.vertex v .nil)

theorem extSquareAt_ok : Derivable R (tm [] (extSquareAt S v)
    (.id (loops S v) (.app (reflFn S v) (.vertex v)) (.app (reflFn S v) (.vertex v)))) := by
  have hb := Derivable.base (R := R) (S := S) .nil
  have hc := Derivable.nil.cons hb
  have hv := Derivable.vertex v hc
  have hL := Derivable.id (.base hc) hv hv
  have hf := reflFn_ok (R := R) hF v .nil
  have hx := Derivable.app (B := loops S v) hF (.base hc) (.id (.base (hc.cons (.base hc)))
    (.vertex v (hc.cons (.base hc))) (.vertex v (hc.cons (.base hc))))
    (reflFn_ok (R := R) hF v hc) (.var hc .zero)
  exact .valueAt (B := loops S v) hF .nil hb hL hf hf (.vertex v .nil) (.fnExt hF hb hL hf hf
    (.lam hF hb (.id hL hx hx) (.refl hL hx)))

theorem extSquare_ok : IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v))
    (extSquare S v) :=
  World.Has.moved (Δ := .empty S R) (lamBeta_ok hF v) (lamBeta_ok hF v) (extSquareAt_ok hF v)

end Ext

/-- The pair of `refl v` and `v`. -/
abbrev reflPair (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .pair .base (.refl (.vertex v)) (.vertex v)

/-- The first component of the eta step of `reflPair`. -/
abbrev etaSquareAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.fstEta (loops S v) .base (reflPair S v)

/-- The same, moved to `fst (reflPair S v)`. -/
abbrev etaSquareFst (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.moved (loops S v) (.fst (reflPair S v)) (.fst (Tm.eta .base (reflPair S v)))
    (.fst (reflPair S v)) (.fst (reflPair S v))
    (.fstBeta .base (.fst (reflPair S v)) (.snd (reflPair S v)))
    (.refl (.fst (reflPair S v))) (etaSquareAt S v)

/-- A closed path from `refl v` to itself that uses the eta step of a pair. -/
def etaSquare (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.moved (loops S v) (.refl (.vertex v)) (.fst (reflPair S v)) (.fst (reflPair S v))
    (.refl (.vertex v)) (.fstBeta .base (.refl (.vertex v)) (.vertex v))
    (.fstBeta .base (.refl (.vertex v)) (.vertex v)) (etaSquareFst S v)

section Eta

variable (v : G.Vertex)

theorem loops_ok' {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) : Derivable R (ty Γ (loops S v)) :=
  .id (.base hΓ) (.vertex v hΓ) (.vertex v hΓ)

theorem baseOver_ok : Derivable R (ty [loops S v] .base) :=
  .base (Derivable.nil.cons (loops_ok' v .nil))

theorem refl_ok : Derivable R (tm [] (.refl (.vertex v)) (loops S v)) :=
  .refl (.base .nil) (.vertex v .nil)

theorem reflPair_ok : Derivable R (tm [] (reflPair S v) (.sig (loops S v) .base)) :=
  .pair (loops_ok' v .nil) (baseOver_ok v) (refl_ok v) (.vertex v .nil)

theorem fstPair_ok : Derivable R (tm [] (.fst (reflPair S v)) (loops S v)) :=
  .fst (loops_ok' v .nil) (baseOver_ok v) (reflPair_ok v)

theorem etaSquareAt_ok : Derivable R (tm [] (etaSquareAt S v)
    (.id (loops S v) (.fst (Tm.eta .base (reflPair S v))) (.fst (reflPair S v)))) := by
  have hL := loops_ok' (R := R) (S := S) v .nil
  have hB := baseOver_ok (R := R) (S := S) v
  have hs := reflPair_ok (R := R) (S := S) v
  exact .mapFst .nil hL hB (.pair hL hB (.fst hL hB hs) (.snd hL hB hs)) hs (.pairEta hL hB hs)

theorem etaSquareFst_ok : Derivable R (tm [] (etaSquareFst S v)
    (.id (loops S v) (.fst (reflPair S v)) (.fst (reflPair S v)))) := by
  have hL := loops_ok' (R := R) (S := S) v .nil
  have hB := baseOver_ok (R := R) (S := S) v
  have hs := reflPair_ok (R := R) (S := S) v
  exact World.Has.moved (Δ := .empty S R) (.fstBeta hL hB (.fst hL hB hs) (.snd hL hB hs))
    (.refl hL (fstPair_ok v)) (etaSquareAt_ok v)

theorem etaSquare_ok : IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v))
    (etaSquare S v) := by
  have hL := loops_ok' (R := R) (S := S) v .nil
  have hB := baseOver_ok (R := R) (S := S) v
  have k := Derivable.fstBeta hL hB (refl_ok v) (.vertex v .nil)
  exact World.Has.moved (Δ := .empty S R) k k (etaSquareFst_ok v)

end Eta

/-! ## Their values -/

section Values

variable {tP tF : I → I → Proj → Proj} (hP : IsTwist tP) (hT : IsTwist tF)
variable (hM : (lineInterp G tP tF).Good S R) (hU : ¬ S.Universe) (hs : ¬ S.Sets)
  (hA : ¬ S.TriangleAll) (hN : ¬ S.Numbers)
    (hη : S.PlainExt) (v : G.Vertex)

theorem twist_still (tw : I → I → Proj → Proj) (r : I) :
    V.twist tw true r still = (square tw).at r := by
  rw [square_at]
  exact congrArg (V.path _) (funext fun s => congrArg V.dot (congrArg (tw r s) (V.pt_dot _)))

include hP hM hU hs hA hN hη

theorem etaSquare_joined : Joined squareTy (eval (lineInterp G tP tF) (etaSquare S v)).2
    fun _ => square tP := by
  let M := lineInterp G tP tF
  have hL := loops_ok' (R := R) (S := S) v .nil
  have hB := baseOver_ok (R := R) (S := S) v
  have hS := reflPair_ok (R := R) (S := S) v
  have k₁ := (sound hM hU hs hA hN hη (etaSquareAt_ok (R := R) (S := S) v)).2
  have k₂ := (sound hM hU hs hA hN hη (etaSquareFst_ok (R := R) (S := S) v)).2
  have k₃ := (sound hM hU hs hA hN hη (etaSquare_ok (R := R) (S := S) v)).2
  have j₁ : Joined squareTy (eval M (etaSquare S v)).2 (eval M (etaSquareFst S v)).2 :=
    joined_moved hM hU hs hA hN hη (refl_ok v) (refl_ok v)
    (u := .fst (reflPair S v)) (u' := .fst (reflPair S v))
    (c := .fstBeta .base (.refl (.vertex v)) (.vertex v))
    (c' := .fstBeta .base (.refl (.vertex v)) (.vertex v)) rfl rfl rfl k₂
  have j₂ : Joined squareTy (eval M (etaSquareFst S v)).2 (eval M (etaSquareAt S v)).2 :=
    joined_moved hM hU hs hA hN hη (fstPair_ok v) (fstPair_ok v)
    (u := .fst (Tm.eta .base (reflPair S v))) (u' := .fst (reflPair S v))
    (c := .fstBeta .base (.fst (reflPair S v)) (.snd (reflPair S v)))
    (c' := .refl (.fst (reflPair S v))) rfl rfl rfl k₁
  refine j₁.trans fib_squareTy k₃ (j₂.trans fib_squareTy k₂ (joined_square hP fun ρ => ?_))
  have hη := (sound hM hU hs hA hN hη (.pairEta hL hB hS)).2
  have e : (eval M (etaSquareAt S v)).2 = sMap loopTy (fun ρ => (ρ 1).fst)
      (fun _ => still.pair (.dot default))
      (eval M (.pairEta (loops S v) .base (reflPair S v))).2 :=
    eval_map M (loops S v) (.fst (.var 1)) (Tm.eta .base (reflPair S v)) (reflPair S v) _
  refine (congrFun e ρ).trans
    ((sMap_eq (K := .nil) (Fib.sig fib_loopTy .base).toOk hη trivial).trans ?_)
  refine congrArg (V.path _) (funext fun τ => congrArg _ ?_)
  have o : sObsBeta (loopTy.sig (.base projSpace)) (.base projSpace) (fun ρ => (ρ 1).pair (ρ 0))
      (fun _ => still.pair (.dot default)) ρ = (still.pair (.dot default)).refl :=
    sObsBeta_const (.sig (Fixed.id (.base _ _)) (.base _ _)) (.base _ _) rfl rfl
  have a : ((eval M (.pairEta (loops S v) .base (reflPair S v) : Tm S)).2 ρ).at (late τ) =
      (V.twist tP true (late τ) still).pair (.dot default) := by
    let y := fun r => (sObsBeta (loopTy.sig (.base projSpace)) (.base projSpace)
      (fun ρ => (ρ 1).pair (ρ 0)) (fun _ => still.pair (.dot default)) ρ).at r
    have b : (eval M (.pairEta (loops S v) .base (reflPair S v) : Tm S)).2 ρ =
      .path (.pair loopTy.sh .dots) fun r => (V.twist tP true r (y r).fst).pair (y r).snd := rfl
    have hy : ∀ r, y r = still.pair (.dot default) := fun r => congrArg (V.at · r) o
    rw [b]
    refine (V.at_path ?_).trans ?_
    · rw [hy, V.fst_pair, twist_still]; rfl
    · rw [hy]; rfl
  exact (congrArg V.fst a).trans (twist_still tP _)

omit hP in
include hT in
theorem extSquare_joined (hF : S.Functions) :
    Joined squareTy (eval (lineInterp G tP tF) (extSquare S v)).2 fun _ => square tF := by
  let M := lineInterp G tP tF
  have k₂ := (sound hM hU hs hA hN hη (extSquareAt_ok (R := R) hF v)).2
  have k₃ := (sound hM hU hs hA hN hη (extSquare_ok (R := R) hF v)).2
  have hβ := (sound hM hU hs hA hN hη (lamBeta_ok (R := R) hF v)).2
  have r : (eval M (.lamBeta (.refl (.vertex v)) (.vertex v) : Tm S)).2 = fun _ => still.refl := rfl
  have hu : (eval M (.app (reflFn S v) (.vertex v))).2 = (eval M (.refl (.vertex v) : Tm S)).2 := by
    funext ρ
    have := ((hβ.pl (ρ := fun _ : Unit => ρ) trivial).2.2 ()).1
    exact this.symm.trans (congrArg (fun f : STm Proj => (f ρ).at 0) r)
  have k : TmOk .nil (eval M (extSquareAt S v)).2 ((eval M (loops S v)).1.id
      (eval M (.refl (.vertex v) : Tm S)).2 (eval M (.refl (.vertex v) : Tm S)).2) := by
    rw [← hu]; exact k₂
  have j : Joined squareTy (eval M (extSquare S v)).2 (eval M (extSquareAt S v)).2 :=
    joined_moved hM hU hs hA hN hη (refl_ok v) (refl_ok v) hu rfl rfl k
  refine j.trans fib_squareTy k₃ (joined_square hT fun ρ => ?_)
  -- the path that extensionality gives
  have hb := Derivable.base (R := R) (S := S) .nil
  have hc := Derivable.nil.cons hb
  have hv := Derivable.vertex v hc
  have hL := Derivable.id (.base hc) hv hv
  have hf := reflFn_ok (R := R) hF v .nil
  have hx := Derivable.app (B := loops S v) hF (.base hc) (.id (.base (hc.cons (.base hc)))
    (.vertex v (hc.cons (.base hc))) (.vertex v (hc.cons (.base hc))))
    (reflFn_ok (R := R) hF v hc) (.var hc .zero)
  have hh : Derivable R (tm [] (reflPaths S v) _) := .lam hF hb (.id hL hx hx) (.refl hL hx)
  have hE := (sound hM hU hs hA hN hη (.fnExt hF hb hL hf hf hh)).2
  have hp := (sound hM hU hs hA hN hη (.pi hF hb hL))
  have e : (eval M (extSquareAt S v)).2 = sMap loopTy (fun ρ => (ρ 1).app (.dot default))
      (eval M (reflFn S v)).2
      (eval M (.fnExt .base (loops S v) (reflFn S v) (reflFn S v) (reflPaths S v))).2 :=
    eval_map M (loops S v) (.app (.var 1) (.vertex v)) (reflFn S v) (reflFn S v) _
  refine (congrFun e ρ).trans ((sMap_eq (K := .nil) hp.toOk hE trivial).trans ?_)
  refine congrArg (V.path _) (funext fun τ => congrArg _ ?_)
  have hh' := (sound hM hU hs hA hN hη hh).2
  have hd : ((STy.base projSpace).Mem ρ (.dot default)) := dot_ok.pl trivial
  refine (sFnExt_app (M := M) (K := .nil) hT.pl hT.side .base (loops S v)
    (f := (eval M (reflFn S v)).2) (f' := (eval M (reflFn S v)).2) (h := (eval M (reflPaths S v)).2)
    hh' trivial hd _).trans ?_
  have hx' := (sound hM hU hs hA hN hη (Derivable.refl hL hx)).2
  have k₁ : ((eval M (reflPaths S v)).2 ρ).app (.dot default) =
      ((eval M (.app (reflFn S v) (.var 0))).2 (cons (.dot default) ρ)).refl :=
    sLam_app_mem (K := .nil) (A := .base projSpace) (B := loopTy.id
      (eval M (.app (reflFn S v) (.var 0))).2 (eval M (.app (reflFn S v) (.var 0))).2)
      .base (.id (.id .base _ _) _ _) hx' trivial hd
  have k₂ : (eval M (.app (reflFn S v) (.var 0))).2 (cons (.dot default) ρ) = still :=
    sLam_app_mem (K := .nil) (A := .base projSpace) (B := loopTy) .base (.id .base _ _)
      ((sound hM hU hs hA hN hη (Derivable.refl (.base hc) hv)).2) trivial hd
  rw [k₁, k₂]
  exact twist_still tF _

end Values

/-! ## The exact condition -/

variable {Z : TwoComplex.{u}} {S : Families.{u} Z.graph}

/-- A closed path from `refl v` to itself that has the twisted square as its value in one
interpretation and the constant one in the other does not come from the cells. -/
theorem not_generated {tP tF : I → I → Proj → Proj}
    (hM : (lineInterp Z.graph tP tF).Good S Z.rel) (hU : ¬ S.Universe) (hs : ¬ S.Sets)
    (hA : ¬ S.TriangleAll) (hN : ¬ S.Numbers)
    (hη : S.PlainExt) {v : Z.graph.Vertex} {t : Tm S}
    (ht : IsPath₂ Z.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t)
    (h₁ : Joined squareTy (eval (lineInterp Z.graph tP tF) t).2 fun _ => square turnAt)
    (h₀ : Joined squareTy (eval (lineInterp Z.graph (fun _ _ x => x) fun _ _ x => x) t).2
      fun _ => square fun _ _ x => x) (d : Deriv Z (.refl v) (.refl v)) :
    ¬ Same₂ Z.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v))
      (derivTerm S d) t := fun h => by
  have hM₀ : (lineInterp Z.graph (fun _ _ x => x) fun _ _ x => x).Good S Z.rel :=
    lineInterp_good isTwist_id isTwist_id (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  have e : eval (lineInterp Z.graph tP tF) (derivTerm S d) =
      eval (lineInterp Z.graph (fun _ _ x => x) fun _ _ x => x) (derivTerm S d) :=
    eval_changed (lineInterp Z.graph (fun _ _ x => x) fun _ _ x => x) tP tF (fun _ _ _ _ _ => rfl)
      (plain_derivTerm d)
  have hd := derivTerm_isPath (S := S) d
  have kd := (sound hM hU hs hA hN hη hd).2
  have kt := (sound hM hU hs hA hN hη ht).2
  have j : Joined squareTy _ _ := joined_of_connected hM hU hs hA hN hη h
  have j₀ : Joined squareTy _ _ := joined_of_connected hM₀ hU hs hA hN hη h
  have kt₀ := (sound hM₀ hU hs hA hN hη ht).2
  have kd₀ := (sound hM₀ hU hs hA hN hη hd).2
  have a := j.trans fib_squareTy kd h₁
  have a₀ := j₀.trans fib_squareTy kd₀ h₀
  rw [e] at a
  exact square_not_joined ((a.symm fib_squareTy kd₀).trans fib_squareTy
    (square_ok isTwist_turnAt) a₀)

end Plot

open Plot in
/-- **When the cells generate all paths between paths, with functions.**  Take a 2-complex with a
vertex, and a calculus without a universe, without the rule for sets and without a triangle of its
own for every term.  If it has functions, it does not have both value rules for extensionality, nor
the expansion path next to the rule `fnExtBeta`.
Every closed path between two base paths is connected to the term of a derivation if and only if the
calculus has the triangle rule for pairs and, if it has functions, one of the two value rules. -/
theorem cells_generate_iff_coherent {Z : TwoComplex.{u}} {S : Families.{u} Z.graph}
    (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll) (hN : ¬ S.Numbers)
    (hη : S.Functions → S.ExtBeta → ¬ S.ExtEta)
    (hE : S.Functions → ¬ (S.ExtBeta ∧ S.ExtRefl)) (v₀ : Z.graph.Vertex) :
    (∀ {v w : Z.graph.Vertex} {p q : BasePath Z.graph v w} {t : Tm S},
      IsPath₂ Z.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv Z p q,
        Same₂ Z.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.Coherent := by
  have hX : S.PlainExt := fun hF hB => ⟨hη hF hB, fun h => hE hF ⟨hB, h.1⟩⟩
  refine ⟨fun h => ⟨?_, fun hF => ?_⟩, fun h t => exists_connected_derivTerm ⟨h, hA, hU, hs, hN,
      hE, hη⟩⟩
  · by_contra hT
    have hM : (lineInterp Z.graph turnAt fun _ _ x => x).Good S Z.rel :=
      lineInterp_good isTwist_turnAt isTwist_id (fun h => absurd h hT) fun _ _ _ _ => rfl
    have hM₀ : (lineInterp Z.graph (fun _ _ x => x) fun _ _ x => x).Good S Z.rel :=
      lineInterp_good isTwist_id isTwist_id (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
    obtain ⟨d, hd⟩ := h (etaSquare_ok v₀)
    exact not_generated hM hU hs hA hN hX (etaSquare_ok v₀)
      (etaSquare_joined isTwist_turnAt hM hU hs hA hN hX v₀)
      (etaSquare_joined isTwist_id hM₀ hU hs hA hN hX v₀) d hd
  · by_contra hE'
    have hM : (lineInterp Z.graph (fun _ _ x => x) turnAt).Good S Z.rel :=
      lineInterp_good isTwist_id isTwist_turnAt (fun _ _ _ _ => rfl) fun h => absurd h hE'
    have hM₀ : (lineInterp Z.graph (fun _ _ x => x) fun _ _ x => x).Good S Z.rel :=
      lineInterp_good isTwist_id isTwist_id (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
    obtain ⟨d, hd⟩ := h (extSquare_ok hF v₀)
    exact not_generated hM hU hs hA hN hX (extSquare_ok hF v₀)
      (extSquare_joined isTwist_turnAt hM hU hs hA hN hX v₀ hF)
      (extSquare_joined isTwist_id hM₀ hU hs hA hN hX v₀ hF) d hd

end ComputationalPaths.DependentPath
