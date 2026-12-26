/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NewLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoops

/-!
# Dependent functions

A calculus with `Functions` has types `Π x : A, B x`, abstraction and application.
The beta step `lamBeta` and extensionality `fnExt` are terms of identity types, like
every other computation of the calculus.

The groupoid model covers these rules, so the results of `Conservative.lean` hold with
dependent functions too: for instance `connected_quote_iff`, that no base paths are
identified.  This file adds the following.

* `Connected.fnExtBeta`: the rule for the values of extensionality paths, for the calculi that
  have it.
* `Connected.app_congr`, `Connected.fnExt`: two functions are connected exactly when
  their values at a variable are (`connected_pi_iff`).
* `Connected.lam_congr`, `Connected.pi_eta`: the two laws of the simply typed calculus
  that are not rules here.
* `extLoop_not_connected`: with dependent functions there is a closed loop at each vertex
  that is no base path, with the triangle rule for pairs or without it, if the calculus
  lacks the value rule.
* `pairsOnly_iff`: so without the value rule the closed paths between vertices are exactly
  the base paths, over all relations, if and only if the calculus has the triangle rule and
  no functions.  This is for calculi without the universe of `Universe.lean`.

The loop comes from extensionality.  A family of paths `h x` from `f x` to `f' x` gives a
path from `f` to `f'`, and this path gives a family again.  Without the value rule nothing
relates the value of this family at `a` to `h a`.  `NoNewLoopsFunctions.lean` proves that the
value rule removes this loop and all others, also in its simple form `fnExtRefl`, and `coherent_iff`
there covers both cases.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ : Ctx S} {A B : Ty S}
  {a b b' f f' : Tm S}

/-- The same families, for the calculus with dependent functions. -/
def Families.withFunctions (S : Families.{u} G) : Families.{u} G := { S with Functions := True }

theorem Families.withFunctions_functions (S : Families.{u} G) : S.withFunctions.Functions :=
  trivial

/-- The same families, for the calculus where the values of all extensionality paths compute.  This
is the only rule for these values.  -/
def Families.withExtBeta (S : Families.{u} G) : Families.{u} G :=
  { S with ExtBeta := True, ExtRefl := False }

/-- The same families, for the calculus where extensionality of the trivial family is trivial.  This
is the only rule for the values of extensionality.  -/
def Families.withExtRefl (S : Families.{u} G) : Families.{u} G :=
  { S with ExtBeta := False, ExtRefl := True }

/-- With the two rules on, dependent functions are allowed in a coherent calculus. -/
theorem Families.coherent_withFunctions (S : Families.{u} G) :
    S.withTriangle.withFunctions.withExtBeta.Coherent := ⟨trivial, fun _ => .inl trivial⟩

/-! ## Laws of functions -/

theorem wkUnder_inst_zero {k : Kind} (t : Exp S k) :
    (t.ren (liftRen Nat.succ)).subst (inst (.var 0)) = t := by
  rw [Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans (Exp.subst_var t)

section Laws

variable (hF : S.Functions) (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
  (hB : Derivable R (ty (A :: Γ) B))
include hF hΓ hA hB

/-- The value of a function at a new variable. -/
theorem Derivable.app_var (hf : Derivable R (tm Γ f (.pi A B))) :
    Derivable R (tm (A :: Γ) (.app f.wk (.var 0)) B) := by
  have hc := hΓ.cons hA
  have := Derivable.app hF (hA.wk_ty hc) (.wkUnder hc hA hB) (hf.wk_tm hc) (.var hc .zero)
  rwa [wkUnder_inst_zero] at this

/-- Connected functions have connected values. -/
theorem Connected.app_congr (hf : Derivable R (tm Γ f (.pi A B)))
    (hf' : Derivable R (tm Γ f' (.pi A B))) (ha : Derivable R (tm Γ a A))
    (h : Connected R Γ (.pi A B) f f') :
    Connected R Γ (B.subst (inst a)) (.app f a) (.app f' a) := by
  have hP := Derivable.pi hF hA hB
  have hc := hΓ.cons hP
  have hu := Derivable.app hF (hA.wk_ty hc) (.wkUnder hc hA hB) (.var hc .zero) (ha.wk_tm hc)
  rw [wkUnder_inst] at hu
  simpa [Exp.subst] using Connected.map hΓ hP (.inst_ty hΓ hB ha) hf hf' hu h

/-- The value at `a` of a path between functions. -/
theorem Derivable.valueAt {p : Tm S} (hf : Derivable R (tm Γ f (.pi A B)))
    (hf' : Derivable R (tm Γ f' (.pi A B))) (ha : Derivable R (tm Γ a A))
    (hp : Derivable R (tm Γ p (.id (.pi A B) f f'))) :
    Derivable R (tm Γ (Tm.valueAt B f f' p a)
      (.id (B.subst (inst a)) (.app f a) (.app f' a))) := by
  have hP := Derivable.pi hF hA hB
  have hc := Derivable.pathCtx hΓ hP hf
  have hu := Derivable.app hF (.wk₂_ty hΓ hP hf hA)
    (.wkUnder hc (hA.wk_ty (hΓ.cons hP)) (.wkUnder (hΓ.cons hP) hA hB))
    (.endVar hΓ hP hf) (.wk₂_tm hΓ hP hf ha)
  rw [wkUnder_inst, wkUnder_inst] at hu
  simpa [Exp.subst, Tm.valueAt] using
    Derivable.map hΓ hP (.inst_ty hΓ hB ha) hf hf' hp hu

/-- **Extensionality.**  Functions with connected values at a variable are connected. -/
theorem Connected.fnExt (hf : Derivable R (tm Γ f (.pi A B)))
    (hf' : Derivable R (tm Γ f' (.pi A B)))
    (h : Connected R (A :: Γ) B (.app f.wk (.var 0)) (.app f'.wk (.var 0))) :
    Connected R Γ (.pi A B) f f' :=
  let ⟨_, hp⟩ := h
  ⟨_, .fnExt hF hA hB hf hf' (.lam hF hA
    (.id hB (.app_var hF hΓ hA hB hf) (.app_var hF hΓ hA hB hf')) hp)⟩

/-- **The value rule for extensionality**, with only the premises that matter.  The path that
`h` gives between `f` and `f'` has the value `h a` at `a`. -/
theorem Connected.fnExtBeta {h : Tm S} (hE : S.ExtBeta) (hf : Derivable R (tm Γ f (.pi A B)))
    (hf' : Derivable R (tm Γ f' (.pi A B)))
    (hh : Derivable R (tm Γ h (.pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))))))
    (ha : Derivable R (tm Γ a A)) :
    Connected R Γ (.id (B.subst (inst a)) (.app f a) (.app f' a))
      (Tm.valueAt B f f' (.fnExt A B f f' h) a) (.app h a) := by
  have hI := Derivable.id hB (.app_var hF hΓ hA hB hf) (.app_var hF hΓ hA hB hf')
  have hv := Derivable.app hF hA hI hh ha
  simp only [Exp.subst, Exp.wk_inst] at hv
  exact ⟨_, .fnExtBeta hF hE hA hB hf hf' hh ha
    (.valueAt hF hΓ hA hB hf hf' ha (.fnExt hF hA hB hf hf' hh)) hv⟩

/-- **Paths between functions** exist exactly when there is a path between the values at a
variable. -/
theorem connected_pi_iff (hf : Derivable R (tm Γ f (.pi A B)))
    (hf' : Derivable R (tm Γ f' (.pi A B))) : Connected R Γ (.pi A B) f f' ↔
      Connected R (A :: Γ) B (.app f.wk (.var 0)) (.app f'.wk (.var 0)) := by
  refine ⟨fun h => ?_, .fnExt hF hΓ hA hB hf hf'⟩
  have hc := hΓ.cons hA
  obtain ⟨p, hp⟩ := h
  have := Connected.app_congr hF hc (hA.wk_ty hc) (.wkUnder hc hA hB) (hf.wk_tm hc)
    (hf'.wk_tm hc) (.var hc .zero) ⟨_, hp.wk_tm hc⟩
  rwa [wkUnder_inst_zero] at this

/-- The beta step at a new variable. -/
theorem Connected.lam_app_var (hb : Derivable R (tm (A :: Γ) b B)) :
    Connected R (A :: Γ) B (.app (Exp.lam A B b).wk (.var 0)) b := by
  have hc := hΓ.cons hA
  have := Derivable.lamBeta hF (hA.wk_ty hc) (.wkUnder hc hA hB)
    (hb.renStable _ _ (hc.cons (hA.wk_ty hc)) ((RenOk.wk Γ A).lift A)) (.var hc .zero)
  rw [wkUnder_inst_zero, wkUnder_inst_zero] at this
  exact ⟨_, this⟩

/-- Abstraction respects paths under the binder. -/
theorem Connected.lam_congr (hb : Derivable R (tm (A :: Γ) b B))
    (hb' : Derivable R (tm (A :: Γ) b' B)) (h : Connected R (A :: Γ) B b b') :
    Connected R Γ (.pi A B) (.lam A B b) (.lam A B b') := by
  have hc := hΓ.cons hA
  have hl := Derivable.lam hF hA hB hb
  have hl' := Derivable.lam hF hA hB hb'
  have hv := Derivable.app_var hF hΓ hA hB hl
  have hv' := Derivable.app_var hF hΓ hA hB hl'
  exact .fnExt hF hΓ hA hB hl hl' ((Connected.lam_app_var hF hΓ hA hB hb).tr hc hB hv hb hv'
    (h.tr hc hB hb hb' hv' ((Connected.lam_app_var hF hΓ hA hB hb').sym hc hB hv' hb')))

/-- **Eta for functions**, from beta and extensionality. -/
theorem Connected.pi_eta (hf : Derivable R (tm Γ f (.pi A B))) :
    Connected R Γ (.pi A B) (.lam A B (.app f.wk (.var 0))) f :=
  have hv := Derivable.app_var hF hΓ hA hB hf
  .fnExt hF hΓ hA hB (.lam hF hA hB hv) hf (.lam_app_var hF hΓ hA hB hv)

end Laws

/-! ## A loop from extensionality -/

/-- The constant function at the vertex `v`. -/
abbrev constFn (S : Families.{u} G) (v : G.Vertex) : Tm S := .lam .base .base (.vertex v)

/-- The path that extensionality gives from the trivial paths at the values of
`constFn v`. -/
abbrev extRefl (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .fnExt .base .base (constFn S v) (constFn S v)
    (.lam .base (.id .base (.app (constFn S v) (.var 0)) (.app (constFn S v) (.var 0)))
      (.refl (.app (constFn S v) (.var 0))))

/-- Its value at `v`: a loop at the value of `constFn v`. -/
abbrev extValue (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.map .base (.app (.var 1) (.vertex v)) (constFn S v) (constFn S v) (extRefl S v)

/-- The same loop, moved to the vertex `v` along the beta step. -/
def extLoop (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.trans .base (.vertex v) (.app (constFn S v) (.vertex v)) (.vertex v)
    (Tm.symm .base (.app (constFn S v) (.vertex v)) (.vertex v) (.lamBeta (.vertex v) (.vertex v)))
    (Tm.trans .base (.app (constFn S v) (.vertex v)) (.app (constFn S v) (.vertex v)) (.vertex v)
      (extValue S v) (.lamBeta (.vertex v) (.vertex v)))

/-- `extLoop v` is a loop at `v`, in every context. -/
theorem Derivable.extLoop (hF : S.Functions) (hΓ : Derivable R (ctx Γ)) (v : G.Vertex) :
    Derivable R (tm Γ (extLoop S v) (.id .base (.vertex v) (.vertex v))) := by
  have hb := Derivable.base (S := S) hΓ
  have hc := hΓ.cons hb
  have hb' := Derivable.base (S := S) hc
  have hv := Derivable.vertex v hΓ
  have hf : Derivable R (tm Γ (constFn S v) (.pi .base .base)) :=
    .lam hF hb hb' (.vertex v hc)
  have ha : Derivable R (tm Γ (.app (constFn S v) (.vertex v)) .base) := .app hF hb hb' hf hv
  have hk : Derivable R (tm Γ (.lamBeta (.vertex v) (.vertex v))
      (.id .base (.app (constFn S v) (.vertex v)) (.vertex v))) :=
    .lamBeta hF hb hb' (.vertex v hc) hv
  have hw : Derivable R (tm (.base :: Γ) (.app (constFn S v) (.var 0)) .base) :=
    .app_var hF hΓ hb hb' hf
  have he : Derivable R (tm Γ (extRefl S v) (.id (.pi .base .base) (constFn S v) (constFn S v))) :=
    .fnExt hF hb hb' hf hf (.lam hF hb (.id hb' hw hw) (.refl hb' hw))
  have hP := Derivable.pi hF hb hb'
  have hE := Derivable.pathCtx hΓ hP hf
  have hE' := Derivable.base (S := S) hE
  have hu : Derivable R (tm (DependentPath.pathCtx Γ (.pi .base .base) (constFn S v))
      (.app (.var 1) (.vertex v)) .base) :=
    .app hF hE' (.base (hE.cons hE')) (.endVar hΓ hP hf) (.vertex v hE)
  exact .trans hΓ hb hv ha hv (.symm hΓ hb ha hv hk)
    (.trans hΓ hb ha ha hv (.map hΓ hP hb hf hf he hu) hk)

section Value

variable (M : Model S) (hS : S.Triangle → (0 : Int) = 0)
  (hE : S.ExtBeta ∨ S.ExtRefl → (1 : Int) = 0)

/-- `constFn v` has the value `v` everywhere. -/
private theorem eval_constFn_app {M : Model S} (v : G.Vertex) (w : M.B.Ob) :
    (SemTm.app (eval M (constFn S v)) (.const (.ob w)) : SemTm M) =
      .const (.ob (M.vertex v)) := by
  refine SemTm.ext (funext fun γ => ?_) (funext fun g => ?_)
  · exact SemTm.lam_app_obj (A := .base M) (B := .base M) _root_.rfl ⟨w, _root_.rfl⟩ _root_.rfl
  · exact SemTm.lam_app_arr (A := .base M) (B := .base M) (Arrow.one_of _root_.rfl)
      ⟨M.B.one w, (Arrow.base_one w).symm⟩ _root_.rfl

private theorem eval_extValue (v : G.Vertex) :
    eval (M.twist 0 1 hS hE) (extValue S v) = .arrow (M.turns hS hE (M.vertex v) 1) := by
  let N := M.twist 0 1 hS hE
  let x : N.B.Ob := M.vertex v
  have hs := N.B.src_one x
  have ht := N.B.tgt_one x
  have k := Arrow.base_one (M := N) x
  have hk : ∀ g, (SemTy.base N).Hom g (.one (.ob x)) := fun _ => ⟨N.B.one x, k.symm⟩
  have F := eval_constFn_app (M := N) v x
  have Fo : ∀ γ, ((eval N (constFn S v) : SemTm N).obj γ).app (.ob x) = .ob x := fun γ =>
    congrArg (fun t : SemTm N => t.obj γ) F
  have Fa : ∀ g, ((eval N (constFn S v) : SemTm N).hom g).app (.one (.ob x)) = .one (.ob x) :=
    fun g => congrArg (fun t : SemTm N => t.hom g) F
  have hp : ∀ γ, (((eval N (extRefl S v) : SemTm N).obj γ).toAr).app (.one (.ob x)) =
      .ar (M.turns hS hE x 1) := by
    intro γ
    have h₁ : ((eval N (.lam .base (.id .base (.app (constFn S v) (.var 0))
        (.app (constFn S v) (.var 0))) (.refl (.app (constFn S v) (.var 0)))) : SemTm N).obj
          γ).app (.ob x) = (Pt.one (.ob x)).toPt := by
      have e : (SemTm.app (eval N (constFn S v)) (.var N 0)).obj (.cons (.ob x) γ) = .ob x :=
        Fo _
      have k := congrArg (fun y => (Pt.one y).toPt) e
      exact (SemTm.lam_app_obj (A := .base N) (B := .id (.base N) _ _)
        (b := .step (.app (eval N (constFn S v)) (.var N 0))) _root_.rfl ⟨x, _root_.rfl⟩
        _root_.rfl).trans k
    suffices h₂ : Ar.mul
        ((Arrow.one ((eval N (constFn S v) : SemTm N).obj γ)).app (.one (.ob x))).ar
        (SemTm.pathAt (eval N (constFn S v)) (eval N (constFn S v)) (eval N (.lam .base (.id .base
          (.app (constFn S v) (.var 0)) (.app (constFn S v) (.var 0)))
            (.refl (.app (constFn S v) (.var 0))))) γ (.ob x)).ar = .ar (M.turns hS hE x 1) by
      exact (SemTm.fnExt_app (A := .base N) (B := .base N) (Arrow.one_of _root_.rfl) (hk _)
        ((congrArg Ar.sk h₂).trans _root_.rfl)).trans h₂
    refine (congr2 Ar.mul (congrArg Arrow.ar (Fa γ.one))
      (congrArg (fun y : Pt N => y.toAr.bend) h₁)).trans ?_
    change Ar.mul (.ar (M.turns hS hE x 0)) (Ar.bend (.ar (M.turns hS hE x 0))) = _
    rw [Ar.bend_ar, Ar.mul_ar (by rw [N.B.src_mul]; exact ht.trans hs.symm)]
    exact congrArg Ar.ar (Prod.ext ((M.B.one_mul _ _ _).trans (M.B.mul_one _ _ _)) _root_.rfl)
  change SemTm.J (.id (.base _) (eval N (.app (constFn S v) (.vertex v)))
    (.app (.var _ 1) (.const (.ob x)))) _ (.step (.app _ _)) _ _ = _
  have F' : eval N (.app (constFn S v) (.vertex v)) = SemTm.const (.ob x) := F
  rw [F']
  refine J_base (q := M.turns hS hE x 0) (q' := M.turns hS hE x 1) (s := M.turns hS hE x 0)
    (fun γ => k.symm) (fun γ => ?_) (fun γ => ?_) _root_.rfl (ht.trans hs.symm) (ht.trans hs.symm)
    _root_.rfl _root_.rfl (fun g => ?_) fun g => ?_
  · exact Arrow.ext ((Fo γ).trans (congrArg Pt.ob hs).symm) ((Fo γ).trans (congrArg Pt.ob ht).symm)
      (hp γ)
  · exact congrArg (fun y => (Pt.one y).toPt) (Fo γ)
  · exact congrArg (fun x => Arrow.one (Pt.ob x)) hs.symm
  · exact (Fa g).trans (congrArg (fun x => Arrow.one (Pt.ob x)) ht.symm)

private theorem eval_extLoop (v : G.Vertex) :
    eval (M.twist 0 1 hS hE) (extLoop S v) = .arrow (M.turns hS hE (M.vertex v) 1) :=
  have F := eval_constFn_app (M := M.twist 0 1 hS hE) v (M.vertex v)
  eval_trans_turns M hS hE (k := 0) (l := 1) _root_.rfl F _root_.rfl
    (eval_symm_turns M hS hE F _root_.rfl _root_.rfl)
    (eval_trans_turns M hS hE (k := 1) (l := 0) F F _root_.rfl (eval_extValue M hS hE v) _root_.rfl)

end Value

/-- **Dependent functions add loops.**  `extLoop v` is not connected to any base path,
also in a calculus with the triangle rule for pairs. -/
theorem extLoop_not_connected (hE : ¬ (S.ExtBeta ∨ S.ExtRefl)) (v : G.Vertex) (p : BasePath G v v) :
    ¬ Connected R [] (.id .base (.vertex v) (.vertex v)) (extLoop S v) (quote S p) := by
  intro h
  have e := h.turns_eq (fun _ => _root_.rfl) (absurd · hE) (M := presentedModel S R)
    presentedModel_validates _root_.rfl _root_.rfl (eval_extLoop _ _ _ v) (eval_quote p)
  rw [Model.twist_arrow] at e
  exact Int.one_ne_zero (congrArg Prod.snd e)

/-- **When there are no new loops, without the value rule.**  Over a graph with a vertex, every
closed path between vertices is connected to a base path if and only if the calculus has the
triangle rule for pairs and no dependent functions.  This is for calculi without the universe,
without the value rules for extensionality, without the rule for sets and without natural numbers.
`coherent_iff` allows these. -/
theorem pairsOnly_iff (hU : ¬ S.Universe) (hE : ¬ (S.ExtBeta ∨ S.ExtRefl)) (hT : ¬ S.Sets)
    (hN : ¬ S.Numbers) (v₀ : G.Vertex) :
    S.PairsOnly ↔ ∀ (v w : G.Vertex) (t : Tm S),
      Derivable R (tm [] t (.id .base (.vertex v) (.vertex w))) →
      ∃ p : BasePath G v w,
        Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p) := by
  refine ⟨fun hS v w t h => exists_connected_quote hS h, fun h => ⟨⟨fun hF => ?_, hU, hT, hN⟩, ?_⟩⟩
  · obtain ⟨p, hp⟩ := h _ _ _ (.extLoop hF .nil v₀)
    exact extLoop_not_connected hE v₀ p hp
  · refine Classical.byContradiction fun hS => ?_
    obtain ⟨p, hp⟩ := h _ _ _ (.etaLoop .nil v₀)
    exact etaLoop_not_connected hS v₀ p hp

end ComputationalPaths.DependentPath
