/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotRules

/-!
# A model with spaces: all rules hold

* `Plot.Interp.Good`: the conditions on an interpretation: edges are continuous paths, relations are
  continuous squares, and the twists are continuous and trivial on the boundary of the square.
  With the triangle rule the twist of the eta step must be trivial, and with the value rule the
  twist of extensionality must be trivial.
* `Plot.sound`: then every derivable judgement holds in the interpretation.  This is for calculi
  without a universe, without the rule for sets, without a triangle for every term, and without the
  expansion path of extensionality next to its value rule, and without the law for both value rules
  (`Families.PlainExt`).
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath Judgement

universe u w

/-- With functions and the value rule `fnExtBeta`, the calculus has no further rule about this step:
neither the expansion path `fnExtEta` nor the simple value rule with the law for both. -/
def Families.PlainExt {G : Graph.{u}} (S : Families.{u} G) : Prop :=
  S.Functions → S.ExtBeta → ¬ S.ExtEta ∧ ¬ (S.ExtRefl ∧ S.ExtReflTriangle)

namespace Plot

variable {X : Type w} [Inhabited X] {G : Graph.{u}} {S : Families.{u} G} (M : Interp G X)

theorem eval_ok {k : Kind} (t : Exp S k) : (eval M t).1.Ok := by
  induction t with
  | base => exact .base
  | sig _ _ iA iB => exact .sig iA iB
  | id _ _ _ iA => exact .id iA _ _
  | pi => exact .pi
  | _ => exact .fam

/-- The meaning of a context. -/
noncomputable def ctxS : Ctx S → SCtx X
  | [] => .nil
  | A :: Γ => (ctxS Γ).ext (eval M A).1 (eval_ok M A)

theorem ext_congr {K : SCtx X} {A A' : STy X} (h : A = A') (hA : A.Ok) (hA' : A'.Ok) :
    K.ext A hA = K.ext A' hA' := by subst h; rfl

theorem wk_ty (A : Ty S) : (eval M A.wk).1 = (eval M A).1.pull tl :=
  congrArg Prod.fst (eval_ren M A Nat.succ)

theorem wk_tm (a : Tm S) : (eval M a.wk).2 = fun ρ => (eval M a).2 (tl ρ) :=
  congrArg Prod.snd (eval_ren M a Nat.succ)

theorem ctxS_path (Γ : Ctx S) (A : Ty S) (a : Tm S) : ctxS M (pathCtx Γ A a) =
    pathS (ctxS M Γ) (eval M A).1 (eval_ok M A) (eval M a).2 := by
  refine ext_congr ?_ _ _
  change (eval M A.wk).1.id (eval M a.wk).2 _ = _
  rw [wk_ty, wk_tm]; rfl

theorem sub_inst (a : Tm S) : subE M (inst a) = fun ρ => cons ((eval M a).2 ρ) ρ := by
  funext ρ i; cases i <;> rfl

theorem sub_inst₂ (b p : Tm S) : subE M (inst₂ b p) = at₂ (eval M b).2 (eval M p).2 := by
  funext ρ i; rcases i with _ | _ | i <;> rfl

theorem inst_ty (B : Ty S) (a : Tm S) : (eval M (B.subst (inst a))).1 =
    (eval M B).1.pull fun ρ => cons ((eval M a).2 ρ) ρ := by
  rw [eval_subst, sub_inst]; rfl

theorem inst₂_ty (B : Ty S) (b p : Tm S) : (eval M (B.subst (inst₂ b p))).1 =
    (eval M B).1.pull (at₂ (eval M b).2 (eval M p).2) := by
  rw [eval_subst, sub_inst₂]; rfl

theorem inst_tm (t a : Tm S) : (eval M (t.subst (inst a))).2 =
    fun ρ => (eval M t).2 (cons ((eval M a).2 ρ) ρ) := by
  rw [eval_subst, sub_inst]; rfl

theorem inst₂_tm (t b p : Tm S) : (eval M (t.subst (inst₂ b p))).2 =
    fun ρ => (eval M t).2 (at₂ (eval M b).2 (eval M p).2 ρ) := by
  rw [eval_subst, sub_inst₂]; rfl

/-! ## The defined operations -/

theorem eval_transport (B : Ty S) (a b p x : Tm S) : (eval M (Tm.transport B a b p x)).2 =
    sTransport (eval M B).1 (eval M p).2 (eval M x).2 := by
  change sJ (eval M B.wk).1 _ _ = _
  rw [wk_ty]; rfl

theorem eval_symm (A : Ty S) (a b p : Tm S) : (eval M (Tm.symm A a b p)).2 =
    sSymm (eval M A).1 (eval M a).2 (eval M p).2 := by
  change sJ ((eval M A.wk.wk).1.id _ (eval M a.wk.wk).2) _ _ = _
  rw [wk_ty, wk_ty, wk_tm, wk_tm]; rfl

theorem eval_trans (A : Ty S) (a b c p q : Tm S) : (eval M (Tm.trans A a b c p q)).2 =
    sTrans (eval M A).1 (eval M a).2 (eval M p).2 (eval M q).2 := by
  change sJ ((eval M A.wk.wk).1.id (eval M a.wk.wk).2 _) _ _ = _
  rw [wk_ty, wk_ty, wk_tm, wk_tm]; rfl

theorem eval_map (Y : Ty S) (u a b p : Tm S) : (eval M (Tm.map Y u a b p)).2 =
    sMap (eval M Y).1 (eval M u).2 (eval M a).2 (eval M p).2 := by
  change sJ ((eval M Y.wk.wk).1.id (eval M (u.subst (inst₂ a (.refl a))).wk.wk).2 _)
    (sRefl (eval M (u.subst (inst₂ a (.refl a)))).2) _ = _
  rw [wk_ty, wk_ty, wk_tm, wk_tm, inst₂_tm]; rfl

theorem subE_shift (f g : Tm S) : subE M (cons f (cons g fun i => .var (i + 2))) =
    fun ρ => cons ((eval M f).2 ρ) (cons ((eval M g).2 ρ) (tl (tl ρ))) := by
  funext ρ i; rcases i with _ | _ | i <;> rfl

theorem eval_onSnd (h a : Tm S) :
    (eval M (Tm.onSnd h a)).2 = sOnSnd (eval M h).2 (eval M a).2 := by
  rw [Tm.onSnd, eval_subst, subE_shift, wk_tm, wk_tm]; rfl

theorem eval_onPair (h : Tm S) : (eval M (Tm.onPair h)).2 = fun ρ =>
    (eval M h).2 (cons (ρ 1).snd (cons (ρ 1).fst (tl (tl ρ)))) := by
  rw [Tm.onPair, eval_subst, subE_shift]; rfl

theorem eval_onFst (B : Ty S) (h a z : Tm S) :
    (eval M (Tm.onFst B h a z)).2 = sOnFst (eval M B).1 (eval M h).2 (eval M z).2 := by
  rw [Tm.onFst, eval_subst, subE_shift, eval_transport, wk_tm, wk_tm,
    eval_ren, eval_ren, lft_ren]
  rfl

theorem eval_map₂ (Y B : Ty S) (h a a' p z z' q : Tm S) :
    (eval M (Tm.map₂ Y B h a a' p z z' q)).2 = sMap₂ (eval M Y).1 (eval M B).1 (eval M h).2
      (eval M a).2 (eval M a').2 (eval M p).2 (eval M z).2 (eval M q).2 := by
  have e : (eval M (.jBeta B.wk a z)).2 =
      sJBeta ((eval M B).1.pull tl) (eval M a).2 (eval M z).2 := by
    change sJBeta (eval M B.wk).1 _ _ = _
    rw [wk_ty]
  simp only [Tm.map₂, eval_trans, eval_symm, eval_map, eval_onSnd, eval_onFst, eval_transport, e,
    inst₂_tm]
  rfl

theorem eval_obsBeta (Y B : Ty S) (h s : Tm S) : (eval M (Tm.obsBeta Y B h s)).2 =
    sObsBeta (eval M Y).1 (eval M B).1 (eval M h).2 (eval M s).2 := by
  rw [Tm.obsBeta, eval_map₂]; rfl

theorem eval_pairVars (B : Ty S) :
    (eval M (Tm.pairVars B)).2 = fun ρ => (ρ 1).pair (ρ 0) := rfl

theorem eval_atPair (C B : Ty S) : (eval M (C.atPair B)).1 =
    (eval M C).1.pull fun ρ => cons ((ρ 1).pair (ρ 0)) (tl (tl ρ)) := by
  rw [Exp.atPair, eval_subst]
  refine congrArg (STy.pull _) (funext fun ρ => funext fun i => ?_)
  cases i <;> rfl

/-! ## Soundness -/

/-- The conditions on an interpretation. -/
structure Interp.Good (S : Families.{u} G) (R : Relations G) : Prop where
  /-- Edges are continuous paths between the points of their vertices. -/
  edge_pl : ∀ {v w : G.Vertex} (e : G.Edge v w), M.space.Pl (M.edge e)
  /-- An edge starts at its source. -/
  edge_zero : ∀ {v w : G.Vertex} (e : G.Edge v w), M.edge e 0 = M.vertex v
  /-- An edge ends at its target. -/
  edge_one : ∀ {v w : G.Vertex} (e : G.Edge v w), M.edge e 1 = M.vertex w
  /-- A relation gives a path between the two base paths. -/
  rel : ∀ {v w : G.Vertex} {p q : BasePath G v w} (K : SCtx X), R v w p q →
    TmOk K (eval M (.rel p q : Tm S)).2
      (eval M (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q))).1
  /-- The twist of the eta step is continuous. -/
  twP_pl : ∀ {P : Type} [TopologicalSpace P] {r s : P → I} {f : P → X}, Continuous r →
    Continuous s → M.space.Pl f → M.space.Pl fun p => M.twP (r p) (s p) (f p)
  /-- It is trivial on the boundary of the square. -/
  twP_side : ∀ r s x, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → M.twP r s x = x
  /-- The twist of extensionality is continuous. -/
  twF_pl : ∀ {P : Type} [TopologicalSpace P] {r s : P → I} {f : P → X}, Continuous r →
    Continuous s → M.space.Pl f → M.space.Pl fun p => M.twF (r p) (s p) (f p)
  /-- It is trivial on the boundary of the square. -/
  twF_side : ∀ r s x, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → M.twF r s x = x
  /-- With the triangle rule the eta step is not twisted. -/
  twP_eq : S.Triangle → ∀ r s x, M.twP r s x = x
  /-- With the value rule extensionality is not twisted. -/
  twF_eq : S.ExtBeta ∨ S.ExtRefl → ∀ r s x, M.twF r s x = x

/-- What a judgement says about the interpretation. -/
def Sound : Judgement S → Prop
  | ctx Γ => ∀ i A, Lookup Γ i A →
      Fib (ctxS M Γ) (eval M A).1 ∧ TmOk (ctxS M Γ) (fun ρ => ρ i) (eval M A).1
  | ty Γ A => Fib (ctxS M Γ) (eval M A).1
  | tm Γ a A => Fib (ctxS M Γ) (eval M A).1 ∧ TmOk (ctxS M Γ) (eval M a).2 (eval M A).1

variable {M} {R : Relations G}

section Rules

variable {K : SCtx X} {A B Y : STy X} {a b f f' h s : STm X}

theorem pair_ok (ha : TmOk K a A) (hb : TmOk K b (B.pull fun ρ => cons (a ρ) ρ)) :
    TmOk K (fun ρ => (a ρ).pair (b ρ)) (A.sig B) :=
  ⟨fun hρ => ⟨fun _ => rfl, ha.pl hρ, hb.pl hρ⟩⟩

theorem fst_ok (hs : TmOk K s (A.sig B)) : TmOk K (fun ρ => (s ρ).fst) A :=
  ⟨fun hρ => (hs.pl hρ).2.1⟩

theorem snd_ok (hs : TmOk K s (A.sig B)) :
    TmOk K (fun ρ => (s ρ).snd) (B.pull fun ρ => cons (s ρ).fst ρ) :=
  ⟨fun hρ => (hs.pl hρ).2.2⟩

theorem eta_eq (hs : TmOk K s (A.sig B)) {ρ : Env X} (hρ : K.Pl fun _ : Unit => ρ) :
    (s ρ).fst.pair (s ρ).snd = s ρ := ((hs.pl hρ).1 ()).symm

/-- The case of a pair, at the projections of `s`. -/
theorem split_ok {C : STy X} {c : STm X} (hA : A.Ok) (hB : B.Ok)
    (hc : TmOk ((K.ext A hA).ext B hB) c (C.pull fun ρ => cons ((ρ 1).pair (ρ 0)) (tl (tl ρ))))
    (hs : TmOk K s (A.sig B)) :
    TmOk K (fun ρ => c (cons (s ρ).snd (cons (s ρ).fst ρ))) (C.pull fun ρ => cons (s ρ) ρ) := by
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have k := (hc.pull ((Sends.id.cons hA (fst_ok hs)).cons hB (snd_ok hs))).pl hρ
  have e : ∀ p, cons ((s (ρ p)).fst.pair (s (ρ p)).snd) (ρ p) = cons (s (ρ p)) (ρ p) := fun p => by
    rw [eta_eq hs (K.comp hρ (g := fun _ : Unit => p) (by fun_prop))]
  change C.Pl (fun p => cons (s (ρ p)) (ρ p)) _
  rw [← funext e]
  exact k

/-- The case of a pair, at two terms. -/
theorem split_pair_ok {C : STy X} {c a b : STm X} (hA : A.Ok) (hB : B.Ok)
    (hc : TmOk ((K.ext A hA).ext B hB) c (C.pull fun ρ => cons ((ρ 1).pair (ρ 0)) (tl (tl ρ))))
    (ha : TmOk K a A) (hb : TmOk K b (B.pull fun ρ => cons (a ρ) ρ)) :
    TmOk K (fun ρ => c (cons (b ρ) (cons (a ρ) ρ))) (C.pull fun ρ => cons ((a ρ).pair (b ρ)) ρ) :=
  hc.pull ((Sends.id.cons hA ha).cons hB hb)

theorem app_ok (hf : TmOk K f (A.pi B)) (ha : TmOk K a A) :
    TmOk K (fun ρ => (f ρ).app (a ρ)) (B.pull fun ρ => cons (a ρ) ρ) :=
  ⟨fun {P _ _} hρ => (hf.pl hρ).2.2 P (fun p => p) _ continuous_id (ha.pl hρ)⟩

open Classical in
theorem sLam_app {ρ : Env X} {x : V X} (hx : x.1 = A.sh)
    (h : A.Mem ρ x → (b (cons x ρ)).1 = B.sh) :
    (sLam A B b ρ).app x = if A.Mem ρ x then b (cons x ρ) else .dflt B.sh := by
  refine V.app_fn (f := fun x => if A.Mem ρ x then b (cons x ρ) else .dflt B.sh) hx ?_
  by_cases hm : A.Mem ρ x
  · rw [if_pos hm]; exact h hm
  · rw [if_neg hm]; rfl

theorem sLam_app_mem (hA : A.Ok) (hB : B.Ok) (hb : TmOk (K.ext A hA) b B) {ρ : Env X}
    (hρ : K.Pl fun _ : Unit => ρ) {x : V X} (hx : A.Mem ρ x) :
    (sLam A B b ρ).app x = b (cons x ρ) :=
  (sLam_app (hx.shape hA) fun hx => hB.shape
    (hb.pl (ρ := fun _ : Unit => cons x ρ) ⟨hρ, hx⟩) ()).trans (if_pos hx)

theorem sLam_ok (hA : A.Ok) (hB : B.Ok) (hb : TmOk (K.ext A hA) b B) :
    TmOk K (sLam A B b) (A.pi B) := by
  refine ⟨fun {P _ ρ} hρ => ⟨fun _ => rfl, fun p x hx hx' => ?_, fun Q _ g a hg ha => ?_⟩⟩
  · exact (sLam_app hx fun h => absurd h hx').trans (if_neg hx')
  · refine Eq.mp (congrArg _ (funext fun q => ?_))
      (hb.pl (ρ := fun q => cons (a q) (ρ (g q))) ⟨K.comp hρ hg, ha⟩)
    exact (sLam_app_mem hA hB hb (K.comp hρ (g := fun _ => g q) (by fun_prop)) (hA.mem ha q)).symm

theorem sLam_plot (hA : A.Ok) (hB : B.Ok) {P : Type} [TopologicalSpace P] {ρ : P → Env X}
    {b : P → STm X} (hb : ∀ (Q : Type) [TopologicalSpace Q] (g : Q → P) (a : Q → V X),
      Continuous g → A.Pl (fun q => ρ (g q)) a → B.Pl (fun q => cons (a q) (ρ (g q)))
        fun q => b (g q) (cons (a q) (ρ (g q)))) :
    (A.pi B).Pl ρ fun p => sLam A B (b p) (ρ p) := by
  have k : ∀ p x, A.Mem (ρ p) x → (sLam A B (b p) (ρ p)).app x = b p (cons x (ρ p)) :=
    fun p x hx => (sLam_app (hx.shape hA) fun hx => hB.shape
      (hb Unit (fun _ => p) (fun _ => x) (by fun_prop) hx) ()).trans (if_pos hx)
  refine ⟨fun _ => rfl, fun p x hx hx' => ?_, fun Q _ g a hg ha => ?_⟩
  · exact (sLam_app hx fun h => absurd h hx').trans (if_neg hx')
  · refine Eq.mp (congrArg _ (funext fun q => ?_)) (hb Q g a hg ha)
    exact (k _ _ (hA.mem ha q)).symm

/-- A function is the function of its values. -/
theorem sLam_eta (_ : A.Ok) (_ : B.Ok) (hf : TmOk K f (A.pi B)) {ρ : Env X}
    (hρ : K.Pl fun _ : Unit => ρ) (hb : ∀ x, A.Mem ρ x → b (cons x ρ) = (f ρ).app x) :
    sLam A B b ρ = f ρ := by
  refine V.fn_ext (s := A.sh) (t := B.sh) rfl ((hf.pl hρ).1 ()) fun x hx => ?_
  refine (sLam_app hx fun hm => ?_).trans ?_
  · rw [hb x hm]; exact V.app_shape ((hf.pl hρ).1 ()) x
  · by_cases hm : A.Mem ρ x
    · exact (if_pos hm).trans (hb x hm)
    · exact (if_neg hm).trans ((hf.pl hρ).2.1 () x hx hm).symm

end Rules

omit [Inhabited X] in
theorem cons_tl (ρ : Env X) : cons (ρ 0) (tl ρ) = ρ := by funext i; cases i <;> rfl

/-- The pair of the two newest variables. -/
theorem pairVars_ok {K : SCtx X} {A B : STy X} (hA : A.Ok) (hB : B.Ok) :
    TmOk ((K.ext A hA).ext B hB) (fun ρ => (ρ 1).pair (ρ 0)) (((A.sig B).pull tl).pull tl) := by
  refine ⟨fun {P _ ρ} h => ⟨fun _ => rfl, h.1.2, ?_⟩⟩
  exact Eq.mp (congrArg (fun e => B.Pl e _) (funext fun p => (cons_tl (tl (ρ p))).symm)) h.2

/-! ### The twisted rules -/

section Twist

variable {tw : I → I → X → X} {K : SCtx X}
variable (hT : ∀ {P : Type} [TopologicalSpace P] {r s : P → I} {f : P → X}, Continuous r →
    Continuous s → M.space.Pl f → M.space.Pl fun p => tw (r p) (s p) (f p))
variable (hE : ∀ r s x, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → tw r s x = x)

theorem twist_eq (B : Ty S) {r : I} {ρ : Env X} {y : V X} (hy : (eval M B).1.Mem ρ y)
    (h : ∀ s x, tw r s x = x) : V.twist tw (isLoop B) r y = y := by
  unfold V.twist
  split_ifs with hB
  · cases B with
    | id A a b =>
        cases A with
        | base =>
            refine V.path_ext (s := .dots) rfl (hy.1 ()) fun s => ?_
            refine (V.at_path (by rfl)).trans ?_
            rw [h]; exact V.dot_pt (hy.2.1.1 ((), s))
        | _ => cases hB
    | _ => cases hB
  · rfl

include hT hE in
theorem twist_pl (B : Ty S) {P : Type} [TopologicalSpace P] {r : P → I} (hr : Continuous r)
    {ρ : P → Env X} {y : P → V X} (hy : (eval M B).1.Pl ρ y) :
    (eval M B).1.Pl ρ fun p => V.twist tw (isLoop B) (r p) (y p) := by
  unfold V.twist
  split_ifs with hB
  · cases B with
    | id A a b =>
        cases A with
        | base =>
            have k := hT (r := fun z : P × I => r z.1) (s := fun z => z.2) (by fun_prop)
              (by fun_prop) hy.2.1.2
            have e : ∀ p s,
                (V.path (X := X) .dots fun s => .dot (tw (r p) s ((y p).at s).pt)).at s =
              .dot (tw (r p) s ((y p).at s).pt) := fun p s => V.at_path rfl
            refine ⟨fun _ => rfl, ⟨fun z => congrArg Sigma.fst (e z.1 z.2), ?_⟩,
              fun p => ⟨?_, ?_⟩⟩
            · refine Eq.mp (congrArg _ (funext fun z => ?_)) k
              exact (V.pt_dot _).symm.trans (congrArg V.pt (e z.1 z.2)).symm
            · refine (e p 0).trans ?_
              rw [hE _ _ _ (.inr (.inr (.inl rfl)))]
              exact (V.dot_pt (hy.2.1.1 (p, 0))).trans (hy.2.2 p).1
            · refine (e p 1).trans ?_
              rw [hE _ _ _ (.inr (.inr (.inr rfl)))]
              exact (V.dot_pt (hy.2.1.1 (p, 1))).trans (hy.2.2 p).2
        | _ => cases hB
    | _ => cases hB
  · exact hy

include hT hE

theorem sFnExt_ok (A B : Ty S) {f f' h : STm X} (hf : TmOk K f ((eval M A).1.pi (eval M B).1))
    (hf' : TmOk K f' ((eval M A).1.pi (eval M B).1))
    (hh : TmOk K h ((eval M A).1.pi ((eval M B).1.id (fun ρ => (f (tl ρ)).app (ρ 0))
      fun ρ => (f' (tl ρ)).app (ρ 0)))) :
    TmOk K (sFnExt tw (isLoop B) (eval M A).1 (eval M B).1 h)
      (((eval M A).1.pi (eval M B).1).id f f') := by
  have oA := eval_ok M A
  have oB := eval_ok M B
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have e : ∀ p r, (sFnExt tw (isLoop B) (eval M A).1 (eval M B).1 h (ρ p)).at r =
      sLam (eval M A).1 (eval M B).1 (fun ρ' => .twist tw (isLoop B) r
        (((h (tl ρ')).app (ρ' 0)).at r)) (ρ p) := fun p r => V.at_path rfl
  have hρ₁ : ∀ p, K.Pl fun _ : Unit => ρ p := fun p => K.comp hρ (by fun_prop)
  have hm : ∀ p x, (eval M A).1.Mem (ρ p) x → ((eval M B).1.id (fun ρ => (f (tl ρ)).app (ρ 0))
      fun ρ => (f' (tl ρ)).app (ρ 0)).Mem (cons x (ρ p)) ((h (ρ p)).app x) := fun p x hx =>
    (hh.pl (hρ₁ p)).2.2 Unit (fun _ => ()) (fun _ => x) (by fun_prop) hx
  refine ⟨fun _ => rfl, ?_, fun p => ⟨?_, ?_⟩⟩
  · refine Eq.mp (congrArg _ (funext fun z => ?_)) (sLam_plot (P := P × I) (ρ := fun z => ρ z.1)
      (b := fun z ρ' => .twist tw (isLoop B) z.2 (((h (tl ρ')).app (ρ' 0)).at z.2)) oA oB
      fun Q _ g a hg ha => ?_)
    · exact (e z.1 z.2).symm
    · have k := (hh.pl hρ).2.2 Q (fun q => (g q).1) a (by fun_prop) ha
      exact twist_pl hT hE B (by fun_prop)
        (oB.comp k.2.1 (g := fun q => (q, (g q).2)) (by fun_prop))
  · refine (e p 0).trans (sLam_eta oA oB hf (hρ₁ p) fun x hx => ?_)
    have k := hm p x hx
    exact (twist_eq B (oB.mem k.2.1 ((), 0)) fun s x => hE _ _ _ (.inl rfl)).trans (k.2.2 ()).1
  · refine (e p 1).trans (sLam_eta oA oB hf' (hρ₁ p) fun x hx => ?_)
    have k := hm p x hx
    exact (twist_eq B (oB.mem k.2.1 ((), 1)) fun s x => hE _ _ _ (.inr (.inl rfl))).trans
      (k.2.2 ()).2

theorem sPairEta_ok (A B : Ty S) {s : STm X} (hA : Fib K (eval M A).1)
    (hB : Fib (K.ext (eval M A).1 hA.toOk) (eval M B).1)
    (hs : TmOk K s ((eval M A).1.sig (eval M B).1)) :
    TmOk K (sPairEta tw (isLoop A && isBase B) (eval M A).1 (eval M B).1 s)
      (((eval M A).1.sig (eval M B).1).id (fun ρ => (s ρ).fst.pair (s ρ).snd) s) := by
  have hS := hA.sig hB
  have hv := pairVars_ok (K := K) hA.toOk hB.toOk
  have hE' := sObsBeta_ok hA hB hv hS hs
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have h := hE'.pl hρ
  have ho : ∀ p, (s (ρ p)).fst.pair (s (ρ p)).snd = s (ρ p) := fun p => ((hs.pl hρ).1 p).symm
  -- the path before the twist
  let y : P → I → V X := fun p r => (sObsBeta ((eval M A).1.sig (eval M B).1) (eval M B).1
    (fun ρ => (ρ 1).pair (ρ 0)) s (ρ p)).at r
  let c := isLoop A && isBase B
  let w : P × I → V X := fun z =>
    if c then (V.twist tw c z.2 (y z.1 z.2).fst).pair (y z.1 z.2).snd else y z.1 z.2
  have hw : ((eval M A).1.sig (eval M B).1).Pl (fun z : P × I => ρ z.1) w ∧
      ∀ p r, r = 0 ∨ r = 1 → w (p, r) = y p r := by
    by_cases hc : c = true
    · have hAc : isLoop A = c := by
        have := hc; simp only [c, Bool.and_eq_true] at this ⊢; rw [this.1, this.2]; rfl
      have hBc : isBase B = true := by
        have := hc; simp only [c, Bool.and_eq_true] at this; exact this.2
      have k := twist_pl hT hE A (r := fun z : P × I => z.2) (by fun_prop) h.2.1.2.1
      rw [hAc] at k
      refine ⟨⟨fun z => ?_, ?_, ?_⟩, fun p r hr => ?_⟩
      · simp only [w, if_pos hc]; rfl
      · simp only [w, if_pos hc]; exact k
      · have k₂ := h.2.1.2.2
        cases B with
        | base => simp only [w, if_pos hc]; exact k₂
        | _ => cases hBc
      · have k₃ := twist_eq (tw := tw) A (r := r) (hA.mem h.2.1.2.1 (p, r)) fun s x =>
          hE _ _ _ (hr.elim .inl fun h => .inr (.inl h))
        rw [hAc] at k₃
        simp only [w, if_pos hc]
        exact (congrArg (V.pair · _) k₃).trans (h.2.1.1 (p, r)).symm
    · refine ⟨?_, fun p r _ => if_neg hc⟩
      simp only [w, if_neg hc]; exact h.2.1
  have e : ∀ p r, (sPairEta tw c (eval M A).1 (eval M B).1 s (ρ p)).at r = w (p, r) :=
    fun p r => V.at_path (hS.shape hw.1 (p, r))
  refine ⟨fun _ => rfl, ?_, fun p => ⟨?_, ?_⟩⟩
  · refine Eq.mp (congrArg _ (funext fun z => ?_)) hw.1
    exact (e z.1 z.2).symm
  · exact (e p 0).trans ((hw.2 p 0 (.inl rfl)).trans (h.2.2 p).1)
  · exact (e p 1).trans ((hw.2 p 1 (.inr rfl)).trans ((h.2.2 p).2.trans (ho p)))

end Twist

theorem sPairEta_eq {tw : I → I → X → X} {K : SCtx X} (A B : Ty S) {s : STm X}
    (h : ∀ r s x, tw r s x = x) (hA : Fib K (eval M A).1)
    (hB : Fib (K.ext (eval M A).1 hA.toOk) (eval M B).1)
    (hs : TmOk K s ((eval M A).1.sig (eval M B).1)) {ρ : Env X} (hρ : K.Pl fun _ : Unit => ρ) :
    sPairEta tw (isLoop A && isBase B) (eval M A).1 (eval M B).1 s ρ =
      sObsBeta ((eval M A).1.sig (eval M B).1) (eval M B).1 (fun ρ => (ρ 1).pair (ρ 0)) s ρ := by
  have hS := hA.sig hB
  have hv := pairVars_ok (K := K) hA.toOk hB.toOk
  have hE := (sObsBeta_ok hA hB hv hS hs).pl hρ
  refine Eq.trans (congrArg (V.path _) (funext fun r => ?_)) (V.path_at (hE.1 ()))
  by_cases hc : (isLoop A && isBase B) = true
  · have hA' : isLoop A = (isLoop A && isBase B) := by
      rw [Bool.and_eq_true] at hc; rw [hc.1, hc.2]; rfl
    refine (if_pos hc).trans ?_
    have k := twist_eq (tw := tw) A (r := r) (hA.mem hE.2.1.2.1 ((), r)) fun s x => h _ _ _
    rw [hA'] at k
    exact (congrArg (V.pair · _) k).trans (hE.2.1.1 ((), r)).symm
  · exact if_neg hc

/-- The interpretations of the two sides of the triangle rule are connected. -/
theorem sTriangle_ok {tw : I → I → X → X} {K : SCtx X} (A B : Ty S) {s : STm X}
    (h : ∀ r s x, tw r s x = x) (hT : ∀ {P : Type} [TopologicalSpace P] {r s : P → I} {f : P → X},
      Continuous r → Continuous s → M.space.Pl f → M.space.Pl fun p => tw (r p) (s p) (f p))
    (hA : Fib K (eval M A).1) (hB : Fib (K.ext (eval M A).1 hA.toOk) (eval M B).1)
    (hs : TmOk K s ((eval M A).1.sig (eval M B).1)) :
    let Y := (eval M A).1.sig (eval M B).1
    let v : STm X := fun ρ => (ρ 1).pair (ρ 0)
    TmOk K (sTriangle Y (eval M B).1 v s)
      ((Y.id (fun ρ => (s ρ).fst.pair (s ρ).snd) (fun ρ => (s ρ).fst.pair (s ρ).snd)).id
        (sMap Y (fun ρ => (ρ 1).fst.pair (ρ 1).snd) (fun ρ => (s ρ).fst.pair (s ρ).snd)
          (sPairEta tw (isLoop A && isBase B) (eval M A).1 (eval M B).1 s))
        (sObsBeta Y (eval M B).1 v s)) := by
  intro Y v
  have hS := hA.sig hB
  have hv := pairVars_ok (K := K) hA.toOk hB.toOk
  have hE := sObsBeta_ok hA hB hv hS hs
  have hP := sPairEta_ok (M := M) hT (fun r s x _ => h r s x) A B hA hB hs
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have k := hE.pl hρ
  have hρ₁ : ∀ p, K.Pl fun _ : Unit => ρ p := fun p => K.comp hρ (by fun_prop)
  refine unmap_ok hS hρ (e := fun p => (sObsBeta Y (eval M B).1 v s (ρ p)).at) k.2.1
    (fun p => (k.2.2 p).1) (fun p => (k.2.2 p).2) (fun p => ?_)
    fun p => (V.path_at (k.1 p)).symm
  refine (sMap_eq hS.toOk hP (hρ₁ p)).trans (congrArg (V.path _) (funext fun τ => ?_))
  refine congrArg _ ?_
  change (V.fst (V.at (sPairEta tw (isLoop A && isBase B) (eval M A).1 (eval M B).1 s (ρ p))
    (late τ))).pair (V.snd (V.at (sPairEta tw (isLoop A && isBase B) (eval M A).1 (eval M B).1 s
      (ρ p)) (late τ))) = _
  rw [sPairEta_eq A B h hA hB hs (hρ₁ p)]
  exact (k.2.1.1 (p, late τ)).symm

/-- The constant path between two terms that have the same values. -/
theorem sRefl_ok' {K : SCtx X} {Y : STy X} {a c : STm X} (hY : Y.Ok) (hc : TmOk K c Y)
    (h : ∀ ρ, (K.Pl fun _ : Unit => ρ) → a ρ = c ρ) : TmOk K (sRefl c) (Y.id a c) := by
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have k := (sRefl_ok hY hc).pl hρ
  exact ⟨k.1, k.2.1, fun p => ⟨(h _ (K.comp hρ (g := fun _ => p) (by fun_prop))).symm, rfl⟩⟩

/-- The value at `x` of the path that extensionality gives, at the time `r`. -/
theorem sFnExt_app {tw : I → I → X → X} {K : SCtx X}
    (hT : ∀ {P : Type} [TopologicalSpace P] {r s : P → I} {f : P → X}, Continuous r →
      Continuous s → M.space.Pl f → M.space.Pl fun p => tw (r p) (s p) (f p))
    (hE : ∀ r s x, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → tw r s x = x) (A B : Ty S) {f f' h : STm X}
    (hh : TmOk K h ((eval M A).1.pi ((eval M B).1.id (fun ρ => (f (tl ρ)).app (ρ 0))
      fun ρ => (f' (tl ρ)).app (ρ 0)))) {ρ : Env X} (hρ : K.Pl fun _ : Unit => ρ) {x : V X}
    (hx : (eval M A).1.Mem ρ x) (r : I) :
    ((sFnExt tw (isLoop B) (eval M A).1 (eval M B).1 h ρ).at r).app x =
      V.twist tw (isLoop B) r (((h ρ).app x).at r) := by
  have oA := eval_ok M A
  have oB := eval_ok M B
  have k := (hh.pl hρ).2.2 Unit (fun _ => ()) (fun _ => x) (by fun_prop) hx
  have e : (sFnExt tw (isLoop B) (eval M A).1 (eval M B).1 h ρ).at r =
      sLam (eval M A).1 (eval M B).1 (fun ρ' => .twist tw (isLoop B) r
        (((h (tl ρ')).app (ρ' 0)).at r)) ρ := V.at_path rfl
  rw [e]
  refine (sLam_app (hx.shape oA) fun _ => ?_).trans (if_pos hx)
  exact oB.shape (twist_pl hT hE B (r := fun _ : Unit => r) (by fun_prop)
    (oB.mem k.2.1 ((), r))) ()

theorem sFnExt_value {tw : I → I → X → X} {K : SCtx X} (A B : Ty S) {f f' h : STm X}
    (hE : ∀ r s x, tw r s x = x)
    (hh : TmOk K h ((eval M A).1.pi ((eval M B).1.id (fun ρ => (f (tl ρ)).app (ρ 0))
      fun ρ => (f' (tl ρ)).app (ρ 0)))) {ρ : Env X} (hρ : K.Pl fun _ : Unit => ρ) {x : V X}
    (hx : (eval M A).1.Mem ρ x) (r : I) :
    ((sFnExt tw (isLoop B) (eval M A).1 (eval M B).1 h ρ).at r).app x = ((h ρ).app x).at r := by
  have k := (hh.pl hρ).2.2 Unit (fun _ => ()) (fun _ => x) (by fun_prop) hx
  exact (sFnExt_app (fun _ _ hf => by simpa only [hE] using hf) (fun r s x _ => hE r s x) A B hh hρ
    hx r).trans (twist_eq B ((eval_ok M B).mem k.2.1 ((), r)) fun s x => hE _ _ _)

theorem vertex_ok (K : SCtx X) (v : G.Vertex) :
    TmOk K (eval M (.vertex v : Tm S)).2 (.base M.space) :=
  ⟨fun _ => ⟨fun _ => rfl, by simpa [eval, Sem.tm] using M.space.const _⟩⟩

theorem edge_ok (hM : M.Good S R) (K : SCtx X) {v w : G.Vertex} (e : G.Edge v w) :
    TmOk K (eval M (.edge e : Tm S)).2 ((STy.base M.space).id (eval M (.vertex v : Tm S)).2
      (eval M (.vertex w : Tm S)).2) := by
  have k : ∀ i, (V.path .dots fun s => V.dot (M.edge e s)).at i = .dot (M.edge e i) :=
    fun i => V.at_path rfl
  refine ⟨fun {P _ ρ} _ => ⟨fun _ => rfl, ⟨fun z => congrArg Sigma.fst (k z.2), ?_⟩,
    fun p => ⟨(k 0).trans (congrArg V.dot (hM.edge_zero e)),
      (k 1).trans (congrArg V.dot (hM.edge_one e))⟩⟩⟩
  refine Eq.mp (congrArg _ (funext fun z => ?_))
    (M.space.comp (hM.edge_pl e) (g := fun z : P × I => z.2) (by fun_prop))
  exact (V.pt_dot _).symm.trans (congrArg V.pt (k z.2)).symm

theorem quote_ok (hM : M.Good S R) (K : SCtx X) {v w : G.Vertex} (p : BasePath G v w) :
    TmOk K (eval M (quote S p)).2 ((STy.base M.space).id (eval M (.vertex v : Tm S)).2
      (eval M (.vertex w : Tm S)).2) := by
  induction p with
  | edge e => exact edge_ok hM K e
  | refl a => exact sRefl_ok .base (vertex_ok K a)
  | symm p ih => rw [quote, eval_symm]; exact sSymm_ok .base (vertex_ok K _) ih
  | trans p q ih ih' => rw [quote, eval_trans]; exact sTrans_ok .base (vertex_ok K _) ih ih'

open DependentPath (cons inst inst₂) in
/-- **All rules hold in the interpretation**, for calculi without a universe, the rule for sets and
the general triangle rule, and without further rules about the step `fnExtBeta`. -/
theorem sound (hM : M.Good S R) (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hTA : ¬ S.TriangleAll)
    (hN : ¬ S.Numbers) (hη : S.PlainExt) {j : Judgement S}
    (h : Derivable R j) : Sound M j := by
  induction h with
  | nil => exact fun i A l => nomatch l
  | @cons Γ A _ _ iΓ iA =>
      intro i B l
      have t := Sends.tl (K := ctxS M Γ) (eval_ok M A)
      cases l with
      | zero => rw [wk_ty]; exact ⟨iA.pull t, ⟨fun h => h.2⟩⟩
      | succ l =>
          have k := iΓ _ _ l
          rw [wk_ty]; exact ⟨k.1.pull t, k.2.pull t⟩
  | base => exact .base
  | fam => exact .fam
  | sig _ _ iA iB => exact iA.sig iB
  | id _ _ _ iA ia ib => exact iA.id ia.2 ib.2
  | var _ l iΓ => exact iΓ _ _ l
  | vertex v => exact ⟨.base, vertex_ok _ v⟩
  | point => exact ⟨.fam, ⟨fun _ _ => rfl⟩⟩
  | edge e => exact ⟨.id .base (vertex_ok _ _) (vertex_ok _ _), edge_ok hM _ e⟩
  | rel _ r =>
      exact ⟨.id (.id .base (vertex_ok _ _) (vertex_ok _ _)) (quote_ok hM _ _) (quote_ok hM _ _),
        hM.rel _ r⟩
  | over =>
      exact ⟨.id .fam ⟨fun _ _ => rfl⟩ ⟨fun _ _ => rfl⟩,
        ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩⟩
  | @pair Γ A B a b _ _ _ _ iA iB ia ib =>
      have k := ib.2
      rw [inst_ty] at k
      exact ⟨iA.sig iB, pair_ok ia.2 k⟩
  | fst _ _ _ iA _ is => exact ⟨iA, fst_ok is.2⟩
  | @snd Γ A B s _ _ _ iA iB is =>
      rw [Sound, inst_ty]
      exact ⟨iB.pull (.cons .id iA.toOk (fst_ok is.2)), snd_ok is.2⟩
  | refl _ _ iA ia => exact ⟨iA.id ia.2 ia.2, sRefl_ok iA.toOk ia.2⟩
  | @J Γ A C a b d p _ _ _ _ _ _ iA ia ib ip iC id =>
      have hC : Fib (pathS (ctxS M Γ) _ iA.toOk (eval M a).2) (eval M C).1 := by
        rw [← ctxS_path]; exact iC
      have hd := id.2
      rw [inst₂_ty] at hd
      rw [Sound, inst₂_ty]
      exact ⟨hC.pull (.at₂ iA.toOk ib.2 ip.2), sJ_ok iA.toOk ip.2 hC hd⟩
  | fstBeta _ _ _ _ iA iB ia ib =>
      exact ⟨iA.id (b := (eval M _).2) ia.2 ia.2, sRefl_ok iA.toOk ia.2⟩
  | @sndBeta Γ A B a b _ _ _ _ iA iB ia ib =>
      have k := ib.2
      rw [inst_ty] at k
      have hBa := iB.pull (.cons .id iA.toOk ia.2)
      have hr := sRefl_ok iA.toOk ia.2
      have e : (eval M (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
        (.snd (.pair B a b)))).2 = sTransport (eval M B).1 (sRefl (eval M a).2) (eval M b).2 :=
          eval_transport ..
      change Fib _ ((eval M _).1.id (eval M (Tm.transport _ _ _ _ _)).2 _) ∧
        TmOk _ _ ((eval M _).1.id (eval M (Tm.transport _ _ _ _ _)).2 _)
      rw [inst_ty, e]
      exact ⟨hBa.id (sTransport_ok iA iB hr k) k,
        sJBeta_ok (C := (eval M B).1.pull tl) iA.toOk ia.2 (iB.pull (Sends.tl _)) k⟩
  | @pairEta Γ A B s _ _ _ iA iB is =>
      exact ⟨(iA.sig iB).id (pair_ok (fst_ok is.2) (snd_ok is.2)) is.2,
        sPairEta_ok hM.twP_pl hM.twP_side A B iA iB is.2⟩
  | @jBeta Γ A C a d _ _ _ _ iA ia iC id =>
      have hC : Fib (pathS (ctxS M Γ) _ iA.toOk (eval M a).2) (eval M C).1 := by
        rw [← ctxS_path]; exact iC
      have hd := id.2
      have hr := sRefl_ok iA.toOk ia.2
      change Fib _ ((eval M _).1.id _ _) ∧ TmOk _ _ ((eval M _).1.id _ _)
      rw [inst₂_ty] at hd ⊢
      exact ⟨(hC.pull (.at₂ iA.toOk ia.2 hr)).id (sJ_ok iA.toOk hr hC hd) hd,
        sJBeta_ok iA.toOk ia.2 hC hd⟩
  | @fnExtRefl Γ A B f _ hE _ _ _ _ _ iA iB ih iv iv' =>
      refine ⟨iv.1.id iv.2 iv'.2, sRefl_ok' iv.1.toOk iv'.2 fun ρ hρ => ?_⟩
      have hf := (ih.2.pl hρ).1 ()
      have oA := eval_ok M A
      have oB := eval_ok M B
      refine (congrArg (V.path _) (funext fun r => ?_)).trans
        (V.path_at (v := (sRefl (eval M f).2 ρ)) (s := .fn (eval M A).1.sh (eval M B).1.sh)
          (congrArg ValShape.path hf))
      refine sLam_eta oA oB ih.2 hρ fun x hx => ?_
      have hm := (ih.2.pl hρ).2.2 Unit (fun _ => ()) (fun _ => x) (by fun_prop) hx
      have e : ((eval M (Tm.reflFam A B f)).2 ρ).app x = (((eval M f).2 ρ).app x).refl := by
        refine (sLam_app (hx.shape oA) fun _ => ?_).trans ((if_pos hx).trans ?_)
        · exact congrArg ValShape.path (V.app_shape (by rw [wk_tm]; exact hf) x)
        · change V.refl (((eval M f.wk).2 (cons x ρ)).app x) = _
          rw [wk_tm]; rfl
      change V.twist M.twF (isLoop B) r ((((eval M (Tm.reflFam A B f)).2 ρ).app x).at r) = _
      rw [e]
      exact twist_eq B (oB.mem hm ()) fun s x => hM.twF_eq (.inr hE) _ _ _
  | @triangle Γ A B Y h s t o _ _ _ _ _ _ _ iA iB is iY ih iE iE' =>
      obtain ⟨rfl, rfl⟩ := o.resolve_left hTA
      refine ⟨iE.1.id iE.2 iE'.2, ?_⟩
      have k := sTriangle_ok A B (hM.twP_eq t) hM.twP_pl iA iB is.2
      change TmOk _ _ (((eval M (.sig A B)).1.id (eval M (Tm.at₂ _ _ _)).2
        (eval M (Tm.at₂ _ _ _)).2).id (eval M (Tm.obsEta _ _ _ _ _)).2
          (eval M (Tm.obsBeta _ _ _ _)).2)
      rw [Tm.obsEta, eval_map, eval_onPair, eval_obsBeta, inst₂_tm, inst₂_tm]
      exact k
  | pi _ _ _ iA iB => exact iA.pi iB
  | lam _ _ _ _ iA iB ib => exact ⟨iA.pi iB, sLam_ok iA.toOk iB.toOk ib.2⟩
  | @app Γ A B f a _ _ _ _ _ iA iB ih ia =>
      rw [Sound, inst_ty]
      exact ⟨iB.pull (.cons .id iA.toOk ia.2), app_ok ih.2 ia.2⟩
  | @lamBeta Γ A B b a _ _ _ _ _ iA iB ib ia =>
      have hBa := iB.pull (.cons .id iA.toOk ia.2)
      have hb := ib.2.pull (.cons .id iA.toOk ia.2)
      have h := fun ρ (hρ : (ctxS M Γ).Pl fun _ : Unit => ρ) =>
        sLam_app_mem iA.toOk iB.toOk ib.2 hρ (ia.2.pl hρ)
      change Fib _ ((eval M _).1.id _ (eval M _).2) ∧ TmOk _ _ ((eval M _).1.id _ (eval M _).2)
      rw [inst_ty, inst_tm]
      exact ⟨hBa.id (app_ok (sLam_ok iA.toOk iB.toOk ib.2) ia.2) hb, sRefl_ok' hBa.toOk hb h⟩
  | @fnExt Γ A B f f' h _ _ _ _ _ _ iA iB i₁ i₂ ih =>
      have k := ih.2
      change TmOk _ _ ((eval M A).1.pi ((eval M B).1.id (fun ρ => ((eval M f.wk).2 ρ).app (ρ 0))
        fun ρ => ((eval M f'.wk).2 ρ).app (ρ 0))) at k
      rw [wk_tm, wk_tm] at k
      exact ⟨(iA.pi iB).id i₁.2 i₂.2, sFnExt_ok hM.twF_pl hM.twF_side A B i₁.2 i₂.2 k⟩
  | @fnExtBeta Γ A B f f' h a _ hE _ _ _ _ _ _ _ _ iA iB i₁ i₂ ih ia iv iv' =>
      have k := ih.2
      change TmOk _ _ ((eval M A).1.pi ((eval M B).1.id (fun ρ => ((eval M f.wk).2 ρ).app (ρ 0))
        fun ρ => ((eval M f'.wk).2 ρ).app (ρ 0))) at k
      rw [wk_tm, wk_tm] at k
      refine ⟨iv.1.id iv.2 iv'.2, ?_⟩
      have hBa := iB.pull (.cons .id iA.toOk ia.2)
      have hx := sFnExt_ok hM.twF_pl hM.twF_side A B i₁.2 i₂.2 k
      have hv := app_ok ih.2 ia.2
      change TmOk _ _ (((eval M _).1.id _ _).id (eval M (Tm.map _ _ _ _ _)).2 _)
      rw [inst_ty, eval_map, inst_ty]
      refine ⟨fun {P _ ρ} hρ => ?_⟩
      have hρ₁ : ∀ p, (ctxS M Γ).Pl fun _ : Unit => ρ p := fun p =>
        (ctxS M Γ).comp hρ (by fun_prop)
      have w := (app_ok k ia.2).pl hρ
      refine unmap_ok hBa hρ
        (e := fun p => (((eval M h).2 (ρ p)).app ((eval M a).2 (ρ p))).at) w.2.1
        (fun p => (w.2.2 p).1) (fun p => (w.2.2 p).2) (fun p => ?_)
        fun p => (V.path_at (w.1 p)).symm
      refine (sMap_eq (iA.pi iB).toOk hx (hρ₁ p)).trans (congrArg (V.path _) (funext fun τ => ?_))
      refine congrArg _ ?_
      have ea : (eval M (.app (.var 1) a.wk.wk)).2 = fun ρ =>
          (ρ 1).app ((eval M a).2 (tl (tl ρ))) := by
        change (fun ρ : Env X => (ρ 1).app ((eval M a.wk.wk).2 ρ)) = _
        rw [wk_tm, wk_tm]
      refine (congrFun ea _).trans ?_
      exact sFnExt_value A B (hM.twF_eq (.inl hE)) k (hρ₁ p) (ia.2.pl (hρ₁ p)) _
  | fnExtEta hF hE h => exact absurd h (hη hF hE).1
  | fnExtTriangle hF hE h => exact absurd h (hη hF hE).1
  | fnExtReflTriangle hF hE h h' => exact absurd ⟨h, h'⟩ (hη hF hE).2
  | univ h => exact absurd h hU
  | el h => exact absurd h hU
  | code h => exact absurd h hU
  | pack h => exact absurd h hU
  | unpack h => exact absurd h hU
  | unpackPack h => exact absurd h hU
  | packUnpack h => exact absurd h hU
  | codeTriangle h => exact absurd h hU
  | ua h => exact absurd h hU
  | uaBeta h => exact absurd h hU
  | isSet h => exact absurd h hs
  | nat h => exact absurd h hN
  | zero h => exact absurd h hN
  | succ h => exact absurd h hN
  | natRec h => exact absurd h hN
  | zeroBeta h => exact absurd h hN
  | succBeta h => exact absurd h hN
  | @split Γ A B C c s _ _ _ _ _ _ iA iB iC ic is =>
      have hc := ic.2
      rw [eval_atPair] at hc
      rw [Sound, inst_ty]
      exact ⟨iC.pull (.cons .id (iA.sig iB).toOk is.2), split_ok iA.toOk iB.toOk hc is.2⟩
  | @splitBeta Γ A B C c a b _ _ _ _ _ _ _ iA iB iC ic ia ib =>
      have hc := ic.2
      have hb := ib.2
      rw [eval_atPair] at hc
      rw [inst_ty] at hb
      have hCp := iC.pull (.cons .id (iA.sig iB).toOk (pair_ok ia.2 hb))
      have ht := split_pair_ok iA.toOk iB.toOk hc ia.2 hb
      change Fib _ ((eval M _).1.id _ (eval M _).2) ∧ TmOk _ _ ((eval M _).1.id _ (eval M _).2)
      rw [inst_ty, inst₂_tm]
      exact ⟨hCp.id ht ht, sRefl_ok hCp.toOk ht⟩

end Plot

end ComputationalPaths.DependentPath
