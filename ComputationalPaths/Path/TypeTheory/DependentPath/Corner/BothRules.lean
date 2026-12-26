/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ClosedPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRulePath

/-!
# Both value rules together

A calculus can have the value rule `fnExtBeta` for extensionality, or the simple value rule
`fnExtRefl`.  With both of them and no law between them there are two paths from the value of
`fnExt` for the trivial paths to the trivial path: one by each rule.

* `Plot.bothRules v`: the closed path that they make together, moved to `refl v`.
* `Dat.turn`: the interpretation where the step `fnExtBeta` has a further twist.  This twist is
  allowed in every calculus if the step `fnExtEta` has it too, because only the rule
  `fnExtTriangle` compares the step `fnExtBeta` with others.
* `bothRules_ar`: the twist changes the area of `bothRules v`.  So this path is not the term of a
  derivation (`Corner/Exact.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath World Judgement
universe u v w

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## The closed path -/

namespace Plot

/-- The function with the constant value `v`. -/
abbrev constFn (S : Families.{u} G) (v : G.Vertex) : Tm S := .lam .base .base (.vertex v)

/-- The value of `constFn` at `v`. -/
abbrev constVal (S : Families.{u} G) (v : G.Vertex) : Tm S := .app (constFn S v) (.vertex v)

/-- The loops at this value. -/
abbrev constLoops (S : Families.{u} G) (v : G.Vertex) : Ty S :=
    .id .base (constVal S v) (constVal S v)

/-- The value of the family of the trivial paths. -/
abbrev reflVal (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .app (Tm.reflFam .base .base (constFn S v)) (.vertex v)

/-- The value of extensionality for this family. -/
abbrev extVal (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.valueAt .base (constFn S v) (constFn S v) (.fnExt .base .base (constFn S v) (constFn S v)
    (Tm.reflFam .base .base (constFn S v))) (.vertex v)

/-- The path of the value rule. -/
abbrev ruleOne (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .fnExtBeta .base .base (constFn S v) (constFn S v) (Tm.reflFam .base .base (constFn S v))
    (.vertex v)

/-- The path of the simple value rule. -/
abbrev ruleTwo (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.valueRuleRefl .base .base (constFn S v) (.vertex v)

/-- The path from the value of the family of trivial paths to the trivial path. -/
abbrev toRefl (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .lamBeta (.refl (.app (constFn S v).wk (.var 0))) (.vertex v)

/-- Both rules, as a closed path at the value of `constFn`. -/
abbrev bothRulesAt (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.moved (constLoops S v) (.refl (constVal S v)) (reflVal S v) (reflVal S v)
    (.refl (constVal S v)) (toRefl S v) (toRefl S v)
    (Tm.trans (constLoops S v) (reflVal S v) (extVal S v) (reflVal S v)
      (Tm.symm (constLoops S v) (extVal S v) (reflVal S v) (ruleOne S v)) (ruleTwo S v))

/-- The type of the closed paths from the trivial path to itself, at a point of the base. -/
abbrev loops₂ (S : Families.{u} G) : Ty S :=
  .id (.id .base (.var 0) (.var 0)) (.refl (.var 0)) (.refl (.var 0))

/-- **Both rules, as a closed path from `refl v` to itself.** -/
def bothRules (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.transport (loops₂ S) (constVal S v) (.vertex v) (.lamBeta (.vertex v) (.vertex v))
    (bothRulesAt S v)

section

variable (hF : S.Functions) (v : G.Vertex)
include hF

theorem constFn_ok : (World.empty S R).Has (constFn S v) (.pi .base .base) := by
  have hc : Derivable R (ctx [(.base : Ty S)]) := Derivable.nil.cons (.base .nil)
  exact .lam hF (.base .nil) (.base hc) (.vertex v hc)

theorem ruleOne_ok (hB : S.ExtBeta) : (World.empty S R).Has (ruleOne S v)
    (.id (constLoops S v) (extVal S v) (reflVal S v)) := by
  have hf := constFn_ok (R := R) hF v
  have hv : (World.empty S R).Has (.vertex v) .base := .vertex v .nil
  exact .fnExtBeta hF hB (.base .nil) (.base (.cons .nil (.base .nil))) hf hf hf.reflFam hv
    ((hf.fnExt₁ hf hf.reflFam).valueAt hv) (hf.reflFam.family_app hv)

theorem ruleTwo_ok (hE : S.ExtRefl) : (World.empty S R).Has (ruleTwo S v)
    (.id (constLoops S v) (extVal S v) (reflVal S v)) :=
  World.Has.valueRuleRefl hE (constFn_ok hF v) (.vertex v .nil)

theorem toRefl_ok : (World.empty S R).Has (toRefl S v)
    (.id (constLoops S v) (reflVal S v) (.refl (constVal S v))) := by
  have hf := constFn_ok (R := R) hF v
  exact .lamBeta hF (.base .nil) (Ty.valuePath_ok hf hf)
    (.refl (.base (.cons .nil (.base .nil))) hf.app_var₁) (.vertex v .nil)

theorem bothRules_ok (hB : S.ExtBeta) (hE : S.ExtRefl) :
    IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) (bothRules S v) := by
  have hb : Derivable R (ty [] (.base : Ty S)) := .base .nil
  have hc : Derivable R (ctx [(.base : Ty S)]) := Derivable.nil.cons hb
  have hx : Derivable R (tm [.base] (.var 0) (.base : Ty S)) := .var hc .zero
  have hL : Derivable R (ty [.base] (.id .base (.var 0) (.var 0) : Ty S)) := .id (.base hc) hx hx
  exact Derivable.transport .nil hb (.id hL (.refl (.base hc) hx) (.refl (.base hc) hx))
    (.app hF hb (.base hc) (constFn_ok hF v) (.vertex v .nil)) (.vertex v .nil)
    (.lamBeta hF hb (.base hc) (.vertex v hc) (.vertex v .nil))
    (World.Has.moved (toRefl_ok hF v) (toRefl_ok hF v)
      ((ruleOne_ok hF v hB).symm₂.trans₂ (ruleTwo_ok hF v hE)))

end

end Plot

/-! ## Terms without the value rule -/

/-- The expression is built from the base, paths and functions, and does not use the step
`fnExtBeta`.  It may use the step `fnExtEta` if `η` is `true`. -/
def Exp.noRuleOne (η : Bool) : {k : Kind} → Exp S k → Bool
  | _, .base => true
  | _, .id A a b => A.noRuleOne η && a.noRuleOne η && b.noRuleOne η
  | _, .pi A B => A.noRuleOne η && B.noRuleOne η
  | _, .var _ => true
  | _, .vertex _ => true
  | _, .refl a => a.noRuleOne η
  | _, .J C a d b p =>
    C.noRuleOne η && a.noRuleOne η && d.noRuleOne η && b.noRuleOne η && p.noRuleOne η
  | _, .jBeta C a d => C.noRuleOne η && a.noRuleOne η && d.noRuleOne η
  | _, .lam A B b => A.noRuleOne η && B.noRuleOne η && b.noRuleOne η
  | _, .app f a => f.noRuleOne η && a.noRuleOne η
  | _, .lamBeta b a => b.noRuleOne η && a.noRuleOne η
  | _, .fnExt A B f f' h =>
    A.noRuleOne η && B.noRuleOne η && f.noRuleOne η && f'.noRuleOne η && h.noRuleOne η
  | _, .fnExtRefl A B f => A.noRuleOne η && B.noRuleOne η && f.noRuleOne η
  | _, .fnExtEta A B f f' p =>
    η && A.noRuleOne η && B.noRuleOne η && f.noRuleOne η && f'.noRuleOne η && p.noRuleOne η
  | _, _ => false

namespace Corner

variable {K L : St}

/-- The same interpretation with other twists of the value rule and of the expansion path. -/
@[reducible] def Interp.turn (I : Interp.{u, v} G) (tV tE : Tw I.B) : Interp.{u, v} G :=
  { I with tV := tV, tE := tE }

/-- Terms without the step `fnExtBeta` do not see its twist, and terms without the step `fnExtEta`
do not see that one. -/
theorem Ev.turn {I : Interp.{u, v} G} {η : Bool} (tV tE : Tw I.B) (hη : η = true → tE = I.tE)
    {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {x : Val K k} (h : Ev I ρ t x) :
    t.noRuleOne η = true → Ev (I.turn tV tE) ρ t x := by
  induction h <;> intro c <;> simp only [Exp.noRuleOne, Bool.and_eq_true, Bool.false_eq_true] at c
  case base => exact .base (I := I.turn tV tE)
  case id iA ia ib => exact .id (iA c.1.1) (ia c.1.2) (ib c.2)
  case pi iA iB => exact .pi (iA c.1) fun f u => iB f u c.2
  case var => exact .var
  case vertex => exact .vertex (I := I.turn tV tE)
  case refl i => exact .refl (i c)
  case J ip iC id => exact .J (ip c.2) (iC c.1.1.1.1) (id c.1.1.2)
  case jBeta i => exact .jBeta (i c.2)
  case lam iA ib => exact .lam (iA c.1.1) fun f u => ib f u c.2
  case app i j => exact .app (i c.1) (j c.2)
  case lamBeta i j => exact .lamBeta (i c.2) (j c.1)
  case fnExt e _ _ _ i i' ih => exact .fnExt e (i c.1.1.2) (i' c.1.2) (ih c.2)
  case fnExtT i i' ih => exact .fnExtT (I := I.turn tV tE) (i c.1.1.2) (i' c.1.2) (ih c.2)
  case fnExtRefl i => exact .fnExtRefl (i c.2)
  case fnExtEta e _ h i => exact .fnExtEta e (i c.2) h
  case fnExtEtaT h i =>
    cases hη c.1.1.1.1.1; exact .fnExtEtaT (I := I.turn tV I.tE) (i c.2) h

/-! ## The areas -/

variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]
variable {D : Dat G H A} {num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A}
variable {ρ : Env.{v + 1} St.one}

/-- The same data with another twist of the value rule.  The expansion path has the same twist, so
that the triangle law between them can hold. -/
@[reducible] def Dat.turn (D : Dat G H A) (a : A) (ha : ∀ h : H, h • a = a) : Dat G H A :=
  { D with aV := a, aE := a, hV := ha, hE := ha }

theorem HasAr.turn {t : Exp S .tm} (a : A) (ha : ∀ h : H, h • a = a)
    {e f : Sec (LT H A St.one).fm.toPre} {n : A} (h : HasAr D num ρ t e f n)
    (ht : t.noRuleOne false = true) : HasAr (D.turn a ha) num ρ t e f n := by
  obtain ⟨x, hx, k⟩ := h
  exact ⟨x, Ev.turn (I := D.J num S) (η := false) (twB a ha) (twB a ha) nofun hx ht, k⟩

/-- A closed path at a point of the base keeps its area when the point moves along a trivial
path. -/
theorem HasAr.transport {s t p q : Exp S .tm}
    (hp : EvM (D.J num S) ρ p ⟨_, Corner.kon (oo H A St.one)⟩) {n : A}
    (h : HasAr D num ρ q (ka _) (ka _) n) :
    HasAr D num ρ (Tm.transport (Plot.loops₂ S) s t p q) (ka _) (ka _) n := by
  obtain ⟨x, hx, rfl⟩ := h
  let k := Corner.kon (X := LT H A St.one) (ka (H := H) (A := A) St.one)
  have hl : line (X := (LT H A St.one).fm) k = ka I₁ := line_kon _
  have hZ : Zt k k = ((LT H A I₁).path (ka _) (ka _) : T I₁) := by rw [Zt, hl]; rfl
  have hB : EvT (D.J num S) (cons ⟨(BT H A St.one).sub pr, line (X := (BT H A St.one).fm)
      (Corner.kon (oo H A St.one))⟩ (ρ.sub pr)) (Plot.loops₂ S) (Zt k k) := by
    rw [hZ]
    have e : line (X := (BT H A St.one).fm) (Corner.kon (oo H A St.one)) = oo H A I₁ :=
      line_const _
    rw [e]
    exact .id (.id .base .var .var) (.refl .var) (.refl .var)
  have e : ∀ i, (Zt k k).sub (side i id) = (LT H A St.one).path (ka _) (ka _) := fun i => by
    rw [hZ]; rfl
  obtain ⟨y, hy⟩ := Dv.of_ty (x := ⟨_, x⟩) (e false).symm
  obtain ⟨z, hz⟩ := Dv.of_ty (x := str (Zt k k) y) (e true)
  refine ⟨z, EvM.cast (ev_transport hp hB (EvM.cast hx hy)) hz, ?_⟩
  rw [ar_str hy.symm hz, ar_kon]; abel

/-- The constant function to the base. -/
noncomputable def cφ (K : St) : Sec ((BT H A K).pi ((BT H A K).const (BT H A K))).fm.toPre where
  val := fun _ => ⟨fun {M} _ _ => (oo H A M).val id, fun _ _ _ _ h => rs_of (X := BT H A K)
    (Y := (BT H A K).const (BT H A K)) (a := oo H A _) (a' := oo H A _) h rfl⟩
  res := fun _ _ => rfl

theorem sapp_cφ (x : Sec (BT H A K).fm.toPre) : sapp (cφ K) x = ⟨BT H A K, oo H A K⟩ :=
  dv_val (oo H A K)

theorem ev_constFn (v : G.Vertex) {K : St} {ρ : Env.{v + 1} K} :
    EvM (D.J num S) ρ (Plot.constFn S v) ⟨_, cφ (H := H) (A := A) K⟩ :=
  .lam .base fun _ _ => EvM.cast .vertex (dv_val _).symm

theorem ev_constLoops (v : G.Vertex) {K : St} {ρ : Env.{v + 1} K} :
    EvT (D.J num S) ρ (Plot.constLoops S v) (LT H A K) := by
  have h : EvM (D.J num S) ρ (Plot.constVal S v) ⟨BT H A K, oo H A K⟩ :=
    EvM.cast (.app (ev_constFn v) .vertex) (sapp_cφ _)
  exact .id .base h h

theorem ev_constVal (v : G.Vertex) {K : St} {ρ : Env.{v + 1} K} :
    EvM (D.J num S) ρ (Plot.constVal S v) ⟨BT H A K, oo H A K⟩ :=
  EvM.cast (.app (ev_constFn v) .vertex) (sapp_cφ _)

theorem toRefl_ar (v : G.Vertex) : HasAr D num ρ (Plot.toRefl S v) (ka _) (ka _) 0 :=
  .kon (.lamBeta .vertex (.refl (EvM.cast (.app (ev_constFn v) .var) (sapp_cφ _))))

section
variable {R : Relations G} (hI : (D.J num S).Good S R) (hT : ¬ S.TriangleAll) (hS : ¬ S.Sets)
variable (hF : S.Functions) (v : G.Vertex)
include hI hT hS hF

/-- The value of the family of trivial paths. -/
theorem ev_reflVal : EvM (D.J num S) ρ (Plot.reflVal S v) ⟨LT H A St.one, ka _⟩ := by
  obtain ⟨X, x, hX, hx⟩ := sound hI hT hS (Plot.toRefl_ok hF v) ρ (fun i A l => nomatch l)
  obtain ⟨y, hy, -⟩ := toRefl_ar (D := D) (num := num) (S := S) (ρ := ρ) v
  cases hX with | id k k₁ k₂ =>
  cases Ev.uniq (k := .ty) k (ev_constLoops v)
  obtain ⟨-, i, -⟩ := T.path_inj (congrArg Dv.ty (Ev.uniq (k := .tm) hy hx))
  cases i; exact k₁

/-- The area of the path of the simple value rule. -/
theorem ruleTwo_ar (hR : S.ExtRefl) : ∃ e, EvM (D.J num S) ρ (Plot.extVal S v) ⟨LT H A St.one, e⟩ ∧
    ∃ n, HasAr D num ρ (Plot.ruleTwo S v) e (ka _) n := by
  obtain ⟨X, x, hX, hx⟩ := sound hI hT hS (Plot.ruleTwo_ok hF v hR) ρ (fun i A l => nomatch l)
  cases hX with | id k k₁ k₂ =>
  cases Ev.uniq (k := .ty) k (ev_constLoops v)
  cases Dv.inj (Ev.uniq (k := .tm) k₂ (ev_reflVal hI hT hS hF v))
  exact ⟨_, k₁, _, x, hx, rfl⟩

/-- The area of the path of the value rule contains the twist. -/
theorem ruleOne_ar (hB : S.ExtBeta) {e : Sec (LT H A St.one).fm.toPre}
    (he : EvM (D.J num S) ρ (Plot.extVal S v) ⟨LT H A St.one, e⟩) :
    ∃ m : A, ∀ (a : A) (ha : ∀ h : H, h • a = a),
      HasAr (D.turn a ha) num ρ (Plot.ruleOne S v) e (ka _) (m + a) := by
  obtain ⟨X, x, hX, hx⟩ := sound hI hT hS (Plot.ruleOne_ok hF v hB) ρ (fun i A l => nomatch l)
  cases hX with | id k k₁ k₂ =>
  cases Ev.uniq (k := .ty) k (ev_constLoops v)
  cases Dv.inj (Ev.uniq (k := .tm) k₂ (ev_reflVal hI hT hS hF v))
  cases Dv.inj (Ev.uniq (k := .tm) k₁ he)
  generalize hv : (⟨_, x⟩ : Dv.{v + 1} St.one) = y at hx
  unfold EvM at hx
  cases hx with
  | fnExtBeta e _ => exact Bool.noConfusion e
  | @fnExtBetaT _ _ _ _ _ _ _ c d q r s w hq hu =>
    obtain ⟨l, i, j⟩ := T.path_inj (congrArg Dv.ty hv)
    obtain ⟨-, i', j'⟩ := T.path_inj l
    cases i'; cases j'; cases i; cases j
    refine ⟨(sq w).ar, fun a ha => ⟨_, .fnExtBetaT (I := (D.turn a ha).J num S)
      (Ev.turn (I := D.J num S) (η := false) (twB a ha) (twB a ha) nofun hq rfl) hu, ?_⟩⟩
    exact Bs.ar_tw a ha (sq w)

omit hI hT hS hF in
theorem noRuleOne_ruleTwo : (Plot.ruleTwo S v).noRuleOne false = true := by
  simp [Tm.valueCenter, Tm.valueAlong, Tm.valueRefl, Tm.valueAt, Tm.map, Tm.trans, Tm.symm,
    Tm.reflFam, Ty.pathsAt, Exp.noRuleOne, Exp.subst, Exp.wkUnder, Exp.ren, Exp.wk, inst, inst₂,
    cons, lift]

/-- The area of both paths together contains the twist. -/
theorem loop_ar (hB : S.ExtBeta) (hR : S.ExtRefl) : ∃ n : A, ∀ (a : A) (ha : ∀ h : H, h • a = a),
    HasAr (D.turn a ha) num ρ (Tm.trans (Plot.constLoops S v) (Plot.reflVal S v) (Plot.extVal S v)
      (Plot.reflVal S v) (Tm.symm (Plot.constLoops S v) (Plot.extVal S v) (Plot.reflVal S v)
        (Plot.ruleOne S v)) (Plot.ruleTwo S v)) (ka _) (ka _) (n - a) := by
  obtain ⟨e, he, n, h₂⟩ := ruleTwo_ar (ρ := ρ) hI hT hS hF v hR
  obtain ⟨m, h₁⟩ := ruleOne_ar hI hT hS hF v hB he
  refine ⟨n - m, fun a ha => ?_⟩
  have hf : EvM ((D.turn a ha).J num S) ρ (Plot.reflVal S v) ⟨LT H A St.one, ka _⟩ :=
    Ev.turn (I := D.J num S) (η := false) (twB a ha) (twB a ha) nofun (ev_reflVal hI hT hS hF v) rfl
  have he' : EvM ((D.turn a ha).J num S) ρ (Plot.extVal S v) ⟨LT H A St.one, e⟩ :=
    Ev.turn (I := D.J num S) (η := false) (twB a ha) (twB a ha) nofun he rfl
  rw [show n - m - a = -(m + a) + n by abel]
  exact HasAr.trans_ty (ev_constLoops v) hf
    (HasAr.symm_ty (ev_constLoops v) he' (h₁ a ha)) (h₂.turn a ha (noRuleOne_ruleTwo v))

/-- **The area of the closed path from both rules contains the twist.** -/
theorem bothRules_ar (hB : S.ExtBeta) (hR : S.ExtRefl) :
    ∃ n : A, ∀ (a : A) (ha : ∀ h : H, h • a = a),
      HasAr (D.turn a ha) num ρ (Plot.bothRules S v) (ka _) (ka _) (n - a) := by
  obtain ⟨n, h⟩ := loop_ar (ρ := ρ) hI hT hS hF v hB hR
  refine ⟨n, fun a ha => HasAr.transport (.lamBeta .vertex .vertex) ?_⟩
  have hf : EvM ((D.turn a ha).J num S) ρ (Plot.reflVal S v) ⟨LT H A St.one, ka _⟩ :=
    Ev.turn (I := D.J num S) (η := false) (twB a ha) (twB a ha) nofun (ev_reflVal hI hT hS hF v) rfl
  exact HasAr.moved_ty (ev_constLoops v) (.refl (ev_constVal v)) hf (toRefl_ar v) (toRefl_ar v)
    (h a ha)

end

end Corner

end ComputationalPaths.DependentPath
