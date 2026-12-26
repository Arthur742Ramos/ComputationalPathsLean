/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundPairs
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundValues
import ComputationalPaths.Path.TypeTheory.DependentPath.Laws

/-!
# Lemmas for the rules

* `OkE`: an environment that fits a context.
* `ev_pairEta`, `ev_fnExt`, `ev_packUnpack`: the three steps that can be twisted have values, and
  without the twist these are the expected ones.
* `ev_quote`: base paths have values.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

/-- `a` has a value of the type `A`. -/
def Has (I : Interp.{u, v} G) (ρ : Env.{v + 1} K) (a : Exp S .tm) (A : Exp S .ty) : Prop :=
  ∃ (X : T K) (x : Sec X.fm.toPre), EvT I ρ A X ∧ EvM I ρ a ⟨X, x⟩

theorem Has.at {ρ : Env.{v + 1} K} {a : Exp S .tm} {A : Exp S .ty} (h : Has I ρ a A) {X : T K}
    (hA : EvT I ρ A X) : ∃ x : Sec X.fm.toPre, EvM I ρ a ⟨X, x⟩ := by
  obtain ⟨X', x, h, h'⟩ := h
  cases (Ev.uniq (k := .ty) h hA : X' = X); exact ⟨x, h'⟩

/-- The environment fits the context. -/
def OkE (I : Interp.{u, v} G) (Γ : Ctx S) (ρ : Env.{v + 1} K) : Prop :=
  ∀ i A, Lookup Γ i A → EvT I ρ A (ρ i).ty

section
variable {ρ : Env.{v + 1} K} {Γ : Ctx S} {X : T.{v + 1} K} {Y : TFam X} {A B : Exp S .ty}

theorem OkE.sub (g : OkE I Γ ρ) (f : L → K) : OkE I Γ (ρ.sub f) :=
  fun i A l => Ev.sub (k := .ty) (g i A l) f

theorem OkE.push (g : OkE I Γ ρ) (hA : EvT I ρ A X) (a : Sec X.fm.toPre) :
    OkE I (A :: Γ) (cons ⟨X, a⟩ ρ) := by
  intro i C l
  cases l with
  | zero => exact Ev.wk (k := .ty) _ hA
  | succ l => exact Ev.wk (k := .ty) _ (g _ _ l)

theorem OkE.ext (g : OkE I Γ ρ) (hA : EvT I ρ A X) (f : L → K) (u : X.el f) :
    OkE I (A :: Γ) (ext ρ X f u) := OkE.push (g.sub f) (Ev.sub (k := .ty) hA f) _

theorem OkE.path (g : OkE I Γ ρ) (hA : EvT I ρ A X) {a : Tm S} {c d : Sec X.fm.toPre}
    (ha : EvM I ρ a ⟨X, c⟩) (p : Sec (X.path c d).fm.toPre) :
    OkE I (pathCtx Γ A a) (cons ⟨_, p⟩ (cons ⟨X, d⟩ ρ)) :=
  OkE.push (g.push hA d) (.id (Ev.wk (k := .ty) _ hA) (Ev.wk (k := .tm) _ ha) .var) p

theorem OkE.extP (g : OkE I Γ ρ) (hA : EvT I ρ A X) {a : Tm S} {c d : Sec X.fm.toPre}
    (ha : EvM I ρ a ⟨X, c⟩) (p : Sec (X.path c d).fm.toPre) : OkE I (pathCtx Γ A a) (extP ρ p) :=
  OkE.path (g.sub pr) (Ev.sub (k := .ty) hA pr) (Ev.sub (k := .tm) ha pr) (conn p)

/-! ## Base paths -/

theorem ev_quote (ρ : Env.{v + 1} K) {a b : G.Vertex} (p : BasePath G a b) :
    ∃ p' : Sec ((I.base K).path (I.pt a K) (I.pt b K)).fm.toPre, EvM I ρ (quote S p) ⟨_, p'⟩ := by
  induction p with
  | edge e => exact ⟨_, .edge⟩
  | refl a => exact ⟨_, .refl .vertex⟩
  | symm p ih => obtain ⟨_, h⟩ := ih; exact ev_symm .base .vertex h
  | trans p q ih ih' =>
    obtain ⟨_, h⟩ := ih; obtain ⟨_, h'⟩ := ih'; exact ev_trans .base .vertex h h'

/-! ## Constant paths -/

theorem ev_transport_kon (hB : EvF I ρ X B Y) {x : Sec X.fm.toPre} {a b p z : Tm S}
    (hp : EvM I ρ p ⟨_, kon x⟩) {y : Sec (Y.at' id (x.val id)).fm.toPre} (hz : EvM I ρ z ⟨_, y⟩) :
    EvM I ρ (Tm.transport B a b p z) ⟨_, tcon y⟩ := by
  refine ev_transport (Z := (Y.at' id (x.val id)).sub pr) (x' := y) hp ?_ hz
  refine Ev.env (k := .ty) (Ev.sub (k := .ty) (hB.at x) pr) ?_
  exact (cons_sub _ _ _).trans
    (congrArg (cons · _) (congrArg (Dv.mk (X.sub pr)) (line_const (X := X.fm) _).symm))

theorem ev_J_refl {C : Exp S .ty} {a b d p : Tm S} {x : Sec X.fm.toPre} {Z : T K}
    (hC : EvT I (cons ⟨_, kon x⟩ (cons ⟨X, x⟩ ρ)) C Z) (hp : EvM I ρ p ⟨_, kon x⟩)
    {y : Sec Z.fm.toPre} (hd : EvM I ρ d ⟨Z, y⟩) : EvM I ρ (.J C a d b p) ⟨Z, tcon y⟩ :=
  Ev.J (Z := Z.sub pr) (d' := y) hp
    (Ev.env (k := .ty) (Ev.sub (k := .ty) hC pr) (extP_kon _ _).symm) hd

/-! ## The eta step for pairs -/

theorem isPB_and : ∀ {A B : Exp S .ty}, (isPB A && isB B) = true →
    ∃ a b, A = .id .base a b ∧ B = .base
  | .id .base a b, .base, _ => ⟨a, b, rfl, rfl⟩

theorem isPB_eq : ∀ {A : Exp S .ty}, isPB A = true → ∃ a b, A = .id .base a b
  | .id .base a b, _ => ⟨a, b, rfl⟩

theorem act_one {X : T.{u} K} (t : Act X.fm)
    (h : ∀ {L : St} {x : L → K} (r : L → Bool) (a : X.fm.fam x), t.op r a = a)
    {a b : Sec X.fm.toPre}
    (p : Sec (X.path a b).fm.toPre) : t.pathT p = p := Sec.ext (Subtype.ext (h _ _))

theorem ev_pairEta (hA : EvT I ρ A X) (hB : EvF I ρ X B Y) {s : Tm S}
    {s' : Sec (X.sig Y).fm.toPre} (hs : EvM I ρ s ⟨_, s'⟩) :
    ∃ q₀ q : Sec ((X.sig Y).path s' s').fm.toPre,
      EvM I ρ (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) ⟨_, q₀⟩ ∧
      EvM I ρ (.pairEta A B s) ⟨_, q⟩ ∧ (I.tP = Tw.one _ → q = q₀) := by
  obtain ⟨q₀, h₀⟩ := ev_obsBeta hA hB hs
  cases e : isPB A && isB B with
  | false => exact ⟨q₀, q₀, h₀, .pairEta e h₀, fun _ => rfl⟩
  | true =>
    obtain ⟨a, b, rfl, rfl⟩ := isPB_and e
    cases hA with | @id _ _ _ _ _ _ c d h₁ _ _ =>
    cases h₁
    obtain rfl : Y = T.const _ (I.base K) := TFam.ext fun f u => Ev.uniq (k := .ty) (hB f u) .base
    refine ⟨q₀, _, h₀, .pairEtaT h₀, fun e => act_one _ (fun r a => ?_) q₀⟩
    refine Sigma.ext (Subtype.ext ?_) HEq.rfl
    change ULift.up (I.tP.op _ _ _) = _
    rw [e]; rfl

/-! ## Functions -/

theorem sapp_dv (φ : Sec (X.pi Y).fm.toPre) (f : L → K) (u : X.el f) :
    sapp (X := X.sub f) (Y := Y.sub f) (φ.sub f) ((X.sub f).fm.sec (f := id) u) =
      (Y.at' f u).dv ((φ.val f).1 id u) :=
  congrArg (fun u => (Y.at' f u).dv ((φ.val f).1 id u)) (X.fm.res_id u)

theorem ev_appVar {t : Tm S} {φ : Sec (X.pi Y).fm.toPre} (h : EvM I ρ t ⟨_, φ⟩) (f : L → K)
    (u : X.el f) : EvM I (Corner.ext ρ X f u) (.app t.wk (.var 0))
    ((Y.at' f u).dv ((φ.val f).1 id u)) :=
  EvM.cast (.app (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f)
    (Ev.wk (k := .tm) _ (Ev.sub (k := .tm) h f)) .var) (sapp_dv φ f u)

theorem ev_homotopies (hB : EvF I ρ X B Y) {t t' : Tm S} {φ ψ : Sec (X.pi Y).fm.toPre}
    (h : EvM I ρ t ⟨_, φ⟩) (h' : EvM I ρ t' ⟨_, ψ⟩) :
    EvF I ρ X (.id B (.app t.wk (.var 0)) (.app t'.wk (.var 0))) (pathFam Y φ ψ) :=
  fun f u => .id (hB f u) (ev_appVar h f u) (ev_appVar h' f u)

theorem exists_pts {t : Tm S} (h : ∀ {L : St} (f : L → K) (u : X.el f),
    ∃ c : Sec (I.base L).fm.toPre, EvM I (Corner.ext ρ X f u) t ⟨_, c⟩) :
    ∃ c : Pts X (I.base K), ∀ {L : St} (f : L → K) (u : X.el f),
      EvM I (Corner.ext ρ X f u) t ⟨I.base L, (I.base K).fm.sec (f := f) (c.at' f u)⟩ := by
  choose c hc using @h
  refine ⟨⟨fun f u => (c f u).val id, fun g f u => ?_⟩, fun f u =>
    EvM.cast (hc f u) (dv_val (c f u)).symm⟩
  have k := Ev.sub (k := .tm) (hc f u) g
  rw [ext_sub] at k
  have k' := Dv.inj (Ev.uniq (k := .tm) k (hc _ _))
  exact (congrArg (fun s : Sec (I.base _).fm.toPre => s.val id) k').symm.trans
      ((c f u).res g id).symm

theorem ev_fnExt (hB : EvF I ρ X B Y) {t t' h : Tm S} {φ ψ : Sec (X.pi Y).fm.toPre}
    (ht : EvM I ρ t ⟨_, φ⟩) (ht' : EvM I ρ t' ⟨_, ψ⟩) {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (hh : EvM I ρ h ⟨_, η⟩) : ∃ q : Sec ((X.pi Y).path φ ψ).fm.toPre,
      EvM I ρ (.fnExt A B t t' h) ⟨_, q⟩ ∧ (I.tF = Tw.one _ → q = sext η) := by
  cases e : isPB B with
  | false => exact ⟨_, .fnExt e ht ht' hh, fun _ => rfl⟩
  | true =>
    obtain ⟨a, b, rfl⟩ := isPB_eq e
    obtain ⟨c, hc⟩ := exists_pts (I := I) (ρ := ρ) (X := X) (t := a) fun f u => by
      have := hB f u
      generalize Y.at' f u = Z at this
      cases this with | id h₁ h₂ h₃ => cases h₁; exact ⟨_, h₂⟩
    obtain ⟨d, hd⟩ := exists_pts (I := I) (ρ := ρ) (X := X) (t := b) fun f u => by
      have := hB f u
      generalize Y.at' f u = Z at this
      cases this with | id h₁ h₂ h₃ => cases h₁; exact ⟨_, h₃⟩
    obtain rfl : Y = c.fam d :=
      TFam.ext fun f u => Ev.uniq (k := .ty) (hB f u) (.id .base (hc f u) (hd f u))
    refine ⟨_, .fnExtT ht ht' hh, fun e => act_one _ (fun {L x} r φ => ?_) _⟩
    refine Subtype.ext ?_
    funext M f u
    refine Subtype.ext ?_
    change ULift.up (I.tF.op _ _ _) = _
    rw [e]; rfl

theorem kon_congr {Z Z' : T.{u} L} {c : Sec Z.fm.toPre} {c' : Sec Z'.fm.toPre}
    (h : Dv.mk Z c = ⟨Z', c'⟩) : Dv.mk _ (kon c) = ⟨_, kon c'⟩ := by cases h; rfl

/-- The trivial paths at the values of a function. -/
noncomputable def skon (φ : Sec (X.pi Y).fm.toPre) : Sec (X.pi (pathFam Y φ φ)).fm.toPre where
  val := fun x => ⟨fun {M} f u => (kon ((Y.at' (x ∘ f) u).fm.sec (f := id)
      ((φ.val (x ∘ f)).1 id u))).val id, fun f g u u' h => rs_of h (by
    subst h
    exact kon_congr ((Y.dv_sub _ g rfl).trans (congrArg (T.dv _)
      (((φ.val (x ∘ f)).2 id g u _ rfl).trans (sapp_at φ (x ∘ f) g _)))))⟩
  res := fun _ _ => rfl

/-- Extensionality for trivial paths gives the trivial path, if there is no twist. -/
theorem sext_skon (φ : Sec (X.pi Y).fm.toPre) : sext (skon φ) = kon φ := by
  refine Sec.ext (Subtype.ext (Subtype.ext ?_))
  funext M f u
  refine ((Y.at' (pr ∘ f) u).fm.res_res pr (gr₀ f) _).trans ?_
  exact ((Y.at' (pr ∘ f) u).fm.res_id _).trans (sapp_at φ pr f u).symm

/-! ## Codes -/

theorem ev_packUnpack (hA : EvT I ρ A X) (h : X.fm.toPre.IsSmall) {x : Tm S}
    {x' : Sec (T.elt (X.fm.shrink h)).fm.toPre} (hx : EvM I ρ x ⟨_, x'⟩) :
    ∃ q : Sec ((T.elt (X.fm.shrink h)).path x' x').fm.toPre,
      EvM I ρ (.packUnpack A x) ⟨_, q⟩ ∧ (I.tC = Tw.one _ → q = kon x') := by
  cases e : isPB A with
  | false => exact ⟨_, .packUnpack e hx, fun _ => rfl⟩
  | true =>
    obtain ⟨a, b, rfl⟩ := isPB_eq e
    cases hA with | id h₁ h₂ h₃ =>
    cases h₁
    refine ⟨_, .packUnpackT h h₂ h₃ hx, fun e => act_one _ (fun r a => ?_) _⟩
    refine (congrArg (fun b => ULift.up ((Fm.shrinkNames _ h).j b)) (Subtype.ext ?_)).trans
      (congrArg ULift.up ((Fm.shrinkNames _ h).ji a.down))
    change ULift.up (I.tC.op _ _ _) = _
    rw [e]; rfl

end

end ComputationalPaths.DependentPath.Corner
