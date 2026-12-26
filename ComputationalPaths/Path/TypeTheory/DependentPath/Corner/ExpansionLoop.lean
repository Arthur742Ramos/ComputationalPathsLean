/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.BothRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundValueRules
import ComputationalPaths.Path.TypeTheory.DependentPath.ExpansionPath

/-!
# The closed path of the expansion path

Some calculi write extensionality with the value rule `fnExtBeta` and an expansion path `fnExtEta`,
and with no law between them.  Then there are two paths from the value of `fnExt` for the values of
a path `p` to the value of `p`: one from the expansion path, and one from the value rule.  The rule
`fnExtTriangle` says that they are connected.

* `Plot.expansionLoop v`: the closed path that they make for the trivial path of a constant
  function, moved to `refl v`.
* `expansion_twist`: in the model the two paths have the same area if the steps `fnExtBeta` and
  `fnExtEta` have the same twist.
* `expansionLoop_ar`: so a twist of `fnExtEta` alone is the area of `expansionLoop v`.  It is
  allowed in every calculus without the rule `fnExtTriangle`, and then this path is not the term of
  a derivation (`Corner/Exact.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath World Judgement
universe u v w

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## The closed path -/

namespace Plot

/-- The value at `v` of the trivial path of `constFn`. -/
abbrev reflAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.valueAt .base (constFn S v) (constFn S v) (.refl (constFn S v)) (.vertex v)

/-- The value at `v` of the path that extensionality gives for the values of the trivial path. -/
abbrev extAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.valueAt .base (constFn S v) (constFn S v) (.fnExt .base .base (constFn S v) (constFn S v)
    (Tm.values .base .base (constFn S v) (constFn S v) (.refl (constFn S v)))) (.vertex v)

/-- The value at `v` of the family of the values of the trivial path. -/
abbrev valuesAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .app (Tm.values .base .base (constFn S v) (constFn S v) (.refl (constFn S v))) (.vertex v)

/-- The path from the expansion path. -/
abbrev sideOne (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.extEta .base .base (constFn S v) (constFn S v) (.refl (constFn S v)) (.vertex v)

/-- The path from the value rule. -/
abbrev sideTwo (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.extEtaBeta .base .base (constFn S v) (constFn S v) (.refl (constFn S v)) (.vertex v)

/-- The path from `reflAt` to the trivial path. -/
abbrev reflAtBeta (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .jBeta (.id (.base : Ty S) (constVal S v).wk.wk (.app (.var 1) (.vertex v))) (constFn S v)
    (.refl (constVal S v))

/-- Both paths together, as a closed path at the trivial path of `constVal`. -/
abbrev expansionLoopAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.moved (constLoops S v) (.refl (constVal S v)) (reflAt S v) (reflAt S v)
    (.refl (constVal S v)) (reflAtBeta S v) (reflAtBeta S v)
    (Tm.trans (constLoops S v) (reflAt S v) (extAt S v) (reflAt S v)
      (Tm.symm (constLoops S v) (extAt S v) (reflAt S v) (sideTwo S v)) (sideOne S v))

/-- **The closed path from the expansion path and the value rule**, from `refl v` to itself. -/
def expansionLoop (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.transport (loops₂ S) (constVal S v) (.vertex v) (.lamBeta (.vertex v) (.vertex v))
    (expansionLoopAt S v)

section

variable (hF : S.Functions) (v : G.Vertex)
include hF

theorem constRefl_ok : (World.empty S R).Has (.refl (constFn S v))
    (.id (.pi .base .base) (constFn S v) (constFn S v)) :=
  have hf := constFn_ok (R := R) hF v
  .refl hf.regular.2 hf

theorem sideOne_ok (hB : S.ExtBeta) (hη : S.ExtEta) : (World.empty S R).Has (sideOne S v)
    (.id (constLoops S v) (extAt S v) (reflAt S v)) :=
  (constRefl_ok hF v).extEta hB hη (.vertex v .nil)

theorem sideTwo_ok (hB : S.ExtBeta) : (World.empty S R).Has (sideTwo S v)
    (.id (constLoops S v) (extAt S v) (reflAt S v)) :=
  (constRefl_ok hF v).extEtaBeta hB (.vertex v .nil)

theorem reflAtBeta_ok : (World.empty S R).Has (reflAtBeta S v)
    (.id (constLoops S v) (reflAt S v) (.refl (constVal S v))) :=
  (constFn_ok hF v).valueAt_refl (.vertex v .nil)

theorem expansionLoop_ok (hB : S.ExtBeta) (hη : S.ExtEta) : IsPath₂ R (.vertex v) (.vertex v)
    (quote S (.refl v)) (quote S (.refl v)) (expansionLoop S v) := by
  have hb : Derivable R (ty [] (.base : Ty S)) := .base .nil
  have hc : Derivable R (ctx [(.base : Ty S)]) := Derivable.nil.cons hb
  have hx : Derivable R (tm [.base] (.var 0) (.base : Ty S)) := .var hc .zero
  have hL : Derivable R (ty [.base] (.id .base (.var 0) (.var 0) : Ty S)) := .id (.base hc) hx hx
  exact Derivable.transport .nil hb (.id hL (.refl (.base hc) hx) (.refl (.base hc) hx))
    (.app hF hb (.base hc) (constFn_ok hF v) (.vertex v .nil)) (.vertex v .nil)
    (.lamBeta hF hb (.base hc) (.vertex v hc) (.vertex v .nil))
    (World.Has.moved (reflAtBeta_ok hF v) (reflAtBeta_ok hF v)
      ((sideTwo_ok hF v hB).symm₂.trans₂ (sideOne_ok hF v hB hη)))

end

end Plot

/-! ## The areas -/

namespace Corner

variable {K L : St} {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]
variable {D : Dat G H A} {num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A}
variable {ρ : Env.{v + 1} St.one}

/-- The same data with another twist of the value rule only. -/
@[reducible] def Dat.turnOne (D : Dat G H A) (a : A) (ha : ∀ h : H, h • a = a) : Dat G H A :=
  { D with aV := a, hV := ha }

theorem HasAr.turnOne {t : Exp S .tm} (a : A) (ha : ∀ h : H, h • a = a)
    {e f : Sec (LT H A St.one).fm.toPre} {n : A} (h : HasAr D num ρ t e f n)
    (ht : t.noRuleOne true = true) : HasAr (D.turnOne a ha) num ρ t e f n := by
  obtain ⟨x, hx, k⟩ := h
  exact ⟨x, Ev.turn (I := D.J num S) (twB a ha) _ (fun _ => rfl) hx ht, k⟩

/-- The area of the step `fnExtBeta` contains its twist. -/
theorem HasAr.fnExtBeta_turn {A₀ : Exp S .ty} {f f' h t : Exp S .tm}
    {e g : Sec (LT H A St.one).fm.toPre} {n : A}
    (k : HasAr D num ρ (.fnExtBeta A₀ .base f f' h t) e g n)
    (hh : (Exp.app h t).noRuleOne true = true) (a : A) (ha : ∀ h : H, h • a = a) :
    HasAr (D.turnOne a ha) num ρ (.fnExtBeta A₀ .base f f' h t) e g (n - D.aV + a) := by
  obtain ⟨x, hx, rfl⟩ := k
  generalize hv : (⟨_, x⟩ : Dv.{v + 1} St.one) = y at hx
  unfold EvM at hx
  cases hx with
  | fnExtBeta e _ => exact Bool.noConfusion e
  | @fnExtBetaT _ _ _ _ _ _ _ c d q r s w hq hu =>
    obtain ⟨l, i, j⟩ := T.path_inj (congrArg Dv.ty hv)
    obtain ⟨-, i', j'⟩ := T.path_inj l
    cases i'; cases j'; cases i; cases j
    cases Dv.inj hv
    refine ⟨_, .fnExtBetaT (I := (D.turnOne a ha).J num S)
      (Ev.turn (I := D.J num S) (twB a ha) _ (fun _ => rfl) hq hh) hu, ?_⟩
    refine (Bs.ar_tw a ha (sq w)).trans ?_
    exact (show (sq w).ar + a = (sq w).ar + D.aV - D.aV + a by abel).trans
      (congrArg (· - D.aV + a) (Bs.ar_tw D.aV D.hV (sq w))).symm

section
variable (hF : (D.J num S).tF = Tw.one _) (hE : D.aE = D.aV) (v : G.Vertex)
include hF hE

/-- **The two paths have the same area**, if the twists of the two steps are the same.  The second
one is a composite of the paths `fnExtBeta` and `lamBeta`. -/
theorem expansion_twist : ∃ e f : Sec (LT H A St.one).fm.toPre,
    EvM (D.J num S) ρ (Plot.extAt S v) ⟨_, e⟩ ∧ EvM (D.J num S) ρ (Plot.reflAt S v) ⟨_, f⟩ ∧
    (∃ m, HasAr D num ρ (Plot.reflAtBeta S v) f (ka _) m) ∧
    (∃ m, HasAr D num ρ (.fnExtBeta .base .base (Plot.constFn S v) (Plot.constFn S v)
      (Tm.values .base .base (Plot.constFn S v) (Plot.constFn S v) (.refl (Plot.constFn S v)))
        (.vertex v)) e f m) ∧
    (∃ m, HasAr D num ρ (.lamBeta (Tm.valueVar .base (Plot.constFn S v) (Plot.constFn S v)
      (.refl (Plot.constFn S v))) (.vertex v)) f f m) ∧
    ∃ n, HasAr D num ρ (Plot.sideOne S v) e f n ∧ HasAr D num ρ (Plot.sideTwo S v) e f n := by
  let X := BT H A St.one
  let Y : TFam X := X.const X
  have hA : EvT (S := S) (D.J num S) ρ .base X := .base
  have hB : EvF (S := S) (D.J num S) ρ X .base Y := fun _ _ => .base
  have hf := ev_constFn (S := S) (D := D) (num := num) (ρ := ρ) v
  have ha : EvM (S := S) (D.J num S) ρ (.vertex v) ⟨X, oo H A St.one⟩ := .vertex
  obtain ⟨η, eη⟩ : ∃ η, η = skon (cφ (H := H) (A := A) St.one) := ⟨_, rfl⟩
  have hp : EvM (S := S) (D.J num S) ρ (.refl (Plot.constFn S v)) ⟨_, sext η⟩ := by
    rw [eη, sext_skon]; exact .refl hf
  have eo : atp η id ((oo H A St.one).val id) = kon (oo H A St.one) := by
    rw [eη, atp_skon]
    rfl
  obtain ⟨t⟩ := exists_etaTwists hB (cφ (H := H) (A := A) St.one) (cφ St.one)
  obtain ⟨η', J, h, h'⟩ := exists_isUn t.t η
  obtain ⟨q, hq, e⟩ := ev_fnExt (A := .base) hB hf hf (ev_values hA hB hf hp h')
  cases e hF
  have E := ev_extEta hB ha hf hf h hq (t.eta hp h)
  have b := fun q => t.beta (twB_congr hE D.hE D.hV) (ρ := ρ) (A := .base) (f := Plot.constFn S v)
    (f' := Plot.constFn S v) (h := Tm.values .base .base (Plot.constFn S v) (Plot.constFn S v)
      (.refl (Plot.constFn S v))) (a := .vertex v) ((oo H A St.one).val id) q
  have T := ev_extEtaBeta hA hB ha hf hf hp h' hq
    fun q => t.beta (twB_congr hE D.hE D.hV) _ q
  have hv := EvM.cast (ev_valueAt' (t' := Plot.constFn S v) hB ha hf hq)
    (congrArg (fun w => Dv.mk _ (mv (W := X) w)) (h' id ((oo H A St.one).val id)))
  have hw := EvM.cast (.app (ev_values (t' := Plot.constFn S v) hA hB hf hp h') ha)
    (congrArg (Dv.mk _) (h' id ((oo H A St.one).val id)))
  have hr : EvM (D.J num S) ρ (Plot.reflAtBeta S v)
      ⟨_, un (W := X) (atp η id ((oo H A St.one).val id))⟩ :=
    EvM.cast (.jBeta (.refl (ev_constVal v)))
      ((un_kon (W := X) (oo H A St.one)).symm.trans (congrArg (fun p => Dv.mk _ (un (W := X)
        (a := oo H A St.one) (b := oo H A St.one) p)) eo.symm))
  refine ⟨_, _, hv, ev_valueAt' hB ha hf hp, ?_, ⟨_, _, b _ hw, rfl⟩,
    ⟨_, _, .lamBeta ha (Ev.env (k := .tm) (ev_valueVar hB hf hp id ((oo H A St.one).val id))
      (ext_id _ _ _)), rfl⟩, _, ⟨_, E, rfl⟩, ⟨_, T, (ar_eq (tri _ _)).symm⟩⟩
  have := (⟨_, _, hr, rfl⟩ : ∃ m, HasAr D num ρ (Plot.reflAtBeta S v)
    (mv (W := X) (atp η id ((oo H A St.one).val id))) (atp η id ((oo H A St.one).val id)) m)
  rw [eo] at this ⊢
  exact this
end

theorem noRuleOne_sideOne (v : G.Vertex) : (Plot.sideOne S v).noRuleOne true = true := by
  simp [Tm.extEta, Tm.valueAt, Tm.map, Tm.values, Tm.valueVar, Exp.noRuleOne, Exp.subst,
    Exp.ren, Exp.wk, inst, inst₂, cons, lift]

section
variable (hF : (D.J num S).tF = Tw.one _) (v : G.Vertex) (a : A) (ha : ∀ h : H, h • a = a)
include hF

/-- The areas of the two paths differ by the difference of the twists. -/
theorem sides_ar : ∃ e f : Sec (LT H A St.one).fm.toPre,
    EvM ((D.turnOne a ha).J num S) ρ (Plot.extAt S v) ⟨_, e⟩ ∧
    EvM ((D.turnOne a ha).J num S) ρ (Plot.reflAt S v) ⟨_, f⟩ ∧
    (∃ m, HasAr (D.turnOne a ha) num ρ (Plot.reflAtBeta S v) f (ka _) m) ∧
    ∃ n, HasAr (D.turnOne a ha) num ρ (Plot.sideOne S v) e f n ∧
      HasAr (D.turnOne a ha) num ρ (Plot.sideTwo S v) e f (n - D.aE + a) := by
  let D₁ := D.turnOne D.aE D.hE
  obtain ⟨e, f, he, hf, ⟨m, hm⟩, ⟨m₁, b₁⟩, ⟨m₂, b₂⟩, n, h₁, h₂⟩ :=
    expansion_twist (D := D₁) (num := num) (S := S) (ρ := ρ) hF rfl v
  have t : ∀ {t : Exp S .tm} {e : Sec (LT H A St.one).fm.toPre}, EvM (D₁.J num S) ρ t ⟨_, e⟩ →
      t.noRuleOne true = true → EvM ((D.turnOne a ha).J num S) ρ t ⟨_, e⟩ := fun h k =>
    Ev.turn (I := D₁.J num S) (twB a ha) _ (fun _ => rfl) h k
  have hn := h₂.unique (HasAr.trans_ty (t := Plot.valuesAt S v)
    (w := Plot.reflAt S v) (ev_constLoops v) he b₁ b₂)
  have he' := t he (by
    simp [Tm.valueAt, Tm.map, Tm.values, Tm.valueVar, Exp.noRuleOne, Exp.subst, Exp.ren,
      Exp.wk, inst, inst₂, cons])
  refine ⟨e, _, he', t hf ?_, ⟨_, hm.turnOne a ha (D := D₁) rfl⟩, n,
    h₁.turnOne a ha (noRuleOne_sideOne v), ?_⟩
  · simp [Tm.valueAt, Tm.map, Exp.noRuleOne, Exp.subst, Exp.wk, Exp.ren, inst₂, cons]
  · have := HasAr.trans_ty (t := Plot.valuesAt S v) (w := Plot.reflAt S v)
      (ev_constLoops v) he' (b₁.fnExtBeta_turn ?_ a ha)
      (b₂.turnOne a ha ?_)
    · refine cast (congrArg _ ?_) this
      rw [hn]; abel
    · simp [Tm.valueAt, Tm.map, Tm.values, Tm.valueVar, Exp.noRuleOne, Exp.subst, Exp.ren,
        Exp.wk, inst, inst₂, cons]
    · simp [Tm.valueAt, Tm.map, Tm.valueVar, Exp.noRuleOne, Exp.subst, Exp.ren,
        Exp.wk, inst, inst₂, cons]

/-- **The area of the closed path of the expansion path** is the difference of the twists of the
steps `fnExtEta` and `fnExtBeta`. -/
theorem expansionLoop_ar :
    HasAr (D.turnOne a ha) num ρ (Plot.expansionLoop S v) (ka _) (ka _) (D.aE - a) := by
  obtain ⟨e, f, he, hf, ⟨m, hm⟩, n, h₁, h₂⟩ := sides_ar (ρ := ρ) (num := num) hF v a ha
  refine HasAr.transport (.lamBeta .vertex .vertex) ?_
  have hl : ∀ {K : St} {ρ : Env.{v + 1} K},
    EvT ((D.turnOne a ha).J num S) ρ (Plot.constLoops S v) (LT H A K) := ev_constLoops v
  have := HasAr.trans_ty hl (t := Plot.reflAt S v) (w := .refl (Plot.constVal S v))
    (.refl (ev_constVal v)) (HasAr.symm_ty hl (t := .refl (Plot.constVal S v)) hf hm)
      (HasAr.trans_ty hl (t := Plot.reflAt S v) (w := .refl (Plot.constVal S v)) hf
        (HasAr.trans_ty hl (t := Plot.extAt S v) (w := Plot.reflAt S v) hf
          (HasAr.symm_ty hl (t := Plot.reflAt S v) he h₂) h₁) hm)
  refine cast (congrArg _ ?_) this
  abel
end

end Corner

end ComputationalPaths.DependentPath
