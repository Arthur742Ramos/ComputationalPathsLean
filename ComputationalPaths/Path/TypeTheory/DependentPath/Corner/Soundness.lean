/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundValueRules

/-!
# All rules hold

`sound`: in an interpretation that respects the relations and has no twist where there is a rule
against it (`Interp.Good`), every derivable judgement holds.  A typed term has a value in the
value of its type.  The calculus may have functions, a univalent universe and numbers.  It has no
rule for sets and not the general triangle rule.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
open ComputationalPaths.DependentPath (Tm)
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

section
variable {ρ : Env.{v + 1} K} {A B : Fm.{v} K} {a b f g h h' : Exp S .tm}

theorem ev_elF (ρ : Env.{v + 1} K) {X : T.{v + 1} K} (hb : EvM I ρ b ⟨T.univ K, scode B⟩) :
    EvF I ρ X (.el b.wk) (X.const (T.elt B)) :=
  fun f _ => .el (A := B.sub f) (Ev.wk (k := .tm) _ (Ev.sub (k := .tm) hb f))

theorem ev_maps (ha : EvM I ρ a ⟨T.univ K, scode A⟩) (hb : EvM I ρ b ⟨T.univ K, scode B⟩) :
    EvT I ρ (Ty.maps a b) ((T.elt A).pi ((T.elt A).const (T.elt B))) :=
  .pi (.el ha) (ev_elF ρ hb)

theorem ev_retract {φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre}
    {γ : Sec ((T.elt B).pi ((T.elt B).const (T.elt A))).fm.toPre}
    (ha : EvM I ρ a ⟨T.univ K, scode A⟩) (hf : EvM I ρ f ⟨_, φ⟩) (hg : EvM I ρ g ⟨_, γ⟩) :
    EvT I ρ (Ty.retract a f g) ((T.elt A).pi ((sround φ γ).fam (T.idp _))) := by
  refine .pi (.el ha) fun {L} x u => ?_
  have hu := ev_appVar hf x u
  refine .id (ev_elF ρ ha x u) ?_ .var
  refine EvM.cast (.app (X := (T.elt B).sub x) (Y := ((T.elt B).const (T.elt A)).sub x)
    (φ := γ.sub x) (Ev.wk (k := .tm) _ (Ev.sub (k := .tm) hg x)) hu) ?_
  exact sapp_dv γ x ((φ.val x).1 id u)

theorem ev_uaBeta {x : Exp S .tm} {φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre}
    {γ : Sec ((T.elt B).pi ((T.elt B).const (T.elt A))).fm.toPre}
    {η : Sec ((T.elt A).pi ((sround φ γ).fam (T.idp _))).fm.toPre}
    {κ : Sec ((T.elt B).pi ((sround γ φ).fam (T.idp _))).fm.toPre} {x' : Sec (T.elt A).fm.toPre}
    (ha : EvM I ρ a ⟨_, scode A⟩) (hb : EvM I ρ b ⟨_, scode B⟩) (hf : EvM I ρ f ⟨_, φ⟩)
    (hg : EvM I ρ g ⟨_, γ⟩) (hh : EvM I ρ h ⟨_, η⟩) (hh' : EvM I ρ h' ⟨_, κ⟩)
    (hx : EvM I ρ x ⟨_, x'⟩) : Has I ρ (.uaBeta a b f g h h' x)
      (.id (.el b) (Tm.transport (.el (.var 0)) a b (.ua a b f g h h') x) (.app f x)) := by
  let D := sQi φ γ η κ
  refine ⟨_, _, ?_, .uaBeta ha hb hf hg hh hh' hx⟩
  refine .id (EvT.cast (.el hb) (congrArg T.elt D.ua_right).symm) ?_ ?_
  · refine ev_transport (Z := T.elt D.ua) (x' := (D.uaZ x').sub (side false id))
      (.ua ha hb hf hg hh hh') (.el (EvM.cast .var ?_)) (EvM.cast hx (D.uaZ_left x').symm)
    exact congrArg (Dv.mk (T.univ _)) (line_ofLine (X := (T.univ K).fm) _ _ _)
  · exact EvM.cast (.app hf hx) (D.uaZ_right x').symm
end

/-- An interpretation of the relations and of the optional rules. -/
structure Interp.Good (I : Interp.{u, v} G) (S : Families.{u} G) (R : Relations G) : Prop where
  rel : ∀ {a b : G.Vertex} {p q : BasePath G a b}, R a b p q → ∀ {K : St} (ρ : Env.{v + 1} K)
    {p' q' : Sec ((I.base K).path (I.pt a K) (I.pt b K)).fm.toPre},
    EvM I ρ (quote S p) ⟨_, p'⟩ → EvM I ρ (quote S q) ⟨_, q'⟩ →
    ∃ c : Sec (((I.base K).path (I.pt a K) (I.pt b K)).path p' q').fm.toPre,
      (c.val id).1.1 = ⟨I.B.res (up (up (Interp.bang K))) (I.rel p q)⟩
  tP : S.Triangle → I.tP = Tw.one _
  tF : S.ExtBeta ∨ S.ExtRefl → I.tF = Tw.one _
  tC : S.CodeTriangle → I.tC = Tw.one _
  tE : S.ExtTriangle → I.tE = I.tV
  tV : S.ExtReflTriangle → I.tV = Tw.one _

/-- What soundness says of a judgement. -/
def Sound (I : Interp.{u, v} G) : Judgement S → Prop
  | .ctx _ => True
  | .ty Γ A => ∀ {K : St} (ρ : Env.{v + 1} K), OkE I Γ ρ → ∃ X, EvT I ρ A X
  | .tm Γ a A => ∀ {K : St} (ρ : Env.{v + 1} K), OkE I Γ ρ → Has I ρ a A

theorem sound_fam {ρ : Env.{v + 1} K} {Γ : Ctx S} {A B : Exp S .ty} {X : T K}
    (g : OkE I Γ ρ) (hA : EvT I ρ A X) (h : Sound I (.ty (A :: Γ) B)) :
    ∃ Y : TFam X, EvF I ρ X B Y := exists_fam fun f u => h _ (g.ext hA f u)

/-- Recursion on a number has a value. -/
theorem exists_rec {ρ : Env.{v + 1} K} {Γ : Ctx S} {C : Exp S .ty} {z s t : Exp S .tm}
    {Y : TFam (T.nat.{v + 1} K)} (g : OkE I Γ ρ) (hC : EvF I ρ (T.nat K) C Y)
    (hz : Has I ρ z (C.subst (inst .zero)))
    (hs : ∀ {ρ' : Env.{v + 1} K}, OkE I (C :: .nat :: Γ) ρ' → Has I ρ' s (Ty.atSucc C)) {n : Nat}
    (ht : EvM I ρ t ⟨T.nat K, num n⟩) :
    ∃ x : Sec (Y.at' id ((num n).val id)).fm.toPre, EvM I ρ (.natRec C z s t) ⟨_, x⟩ := by
  have step : ∀ (i : Nat) (x : Sec (Y.at' id ((num i).val id)).fm.toPre),
      ∃ y : Sec (Y.at' id ((num (i + 1)).val id)).fm.toPre,
        EvM I (cons ⟨_, x⟩ (cons ⟨T.nat K, num i⟩ ρ)) s ⟨_, y⟩ := fun i x => by
    refine (hs ((g.push .nat (num i)).push (hC.at (num i)) x)).at ?_
    refine Ev.subst (k := .ty) (fun j => ?_) (hC.at (num (i + 1)))
    cases j with
    | zero => exact .succ .var
    | succ j => exact .var
  choose f hf using step
  obtain ⟨x₀, h₀⟩ := hz.at (Ev.inst (k := .ty) .zero (hC.at (num 0)))
  let r : (i : Nat) → Sec (Y.at' id ((num i).val id)).fm.toPre := fun i =>
    Nat.rec x₀ (fun i x => f i x) i
  exact ⟨r n, .natRec (fun i => ⟨_, r i⟩) ht h₀ fun i _ => hf i (r i)⟩

/-- The value of recursion on a successor. -/
theorem ev_recSucc {ρ : Env.{v + 1} K} {C : Exp S .ty} {z s t : Exp S .tm} {n : Nat} {x : Dv K}
    (ht : EvM I ρ t ⟨T.nat K, num n⟩) (h : EvM I ρ (.natRec C z s (.succ t)) x) :
    EvM I ρ (s.subst (inst₂ t (.natRec C z s t))) x := by
  cases h with | natRec r h hz hs =>
  cases num_inj (Ev.uniq (k := .tm) h (.succ ht))
  exact Ev.inst₂ (k := .tm) ht (.natRec r ht hz fun i h => hs i (by omega)) (hs n (by omega))

/-- The case of a pair has a value at the components of a pair. -/
theorem exists_case {ρ : Env.{v + 1} K} {Γ : Ctx S} {A B C : Exp S .ty} {c : Exp S .tm} {X : T K}
    {Y : TFam X} {Z : T K} (g : OkE I Γ ρ) (hA : EvT I ρ A X) (hB : EvF I ρ X B Y)
    (hc : Sound I (.tm (B :: A :: Γ) c (C.atPair B))) (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) (hC : EvT I (cons ⟨_, spair Y a b⟩ ρ) C Z) :
    ∃ c' : Sec Z.fm.toPre, EvM I (cons ⟨_, b⟩ (cons ⟨X, a⟩ ρ)) c ⟨Z, c'⟩ := by
  refine (hc _ ((g.push hA a).push (hB.at a) b)).at (Ev.subst (k := .ty) (fun i => ?_) hC)
  cases i with
  | zero => exact ev_pairVars hB a b
  | succ i => exact .var

variable {R : Relations G}

set_option maxHeartbeats 1000000 in
/-- **Every derivable judgement holds in the interpretation.** -/
theorem sound (hI : I.Good S R) (hT : ¬ S.TriangleAll) (hS : ¬ S.Sets) {j : Judgement S}
    (d : Derivable R j) : Sound I j := by
  induction d with
  | nil => trivial
  | cons => trivial
  | base => exact fun ρ g => ⟨_, .base⟩
  | fam => exact fun ρ g => ⟨_, .fam⟩
  | sig _ _ iA iB =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    exact ⟨_, .sig hA hB⟩
  | id _ _ _ iA ia ib =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g
    obtain ⟨a', ha⟩ := (ia ρ g).at hA; obtain ⟨b', hb⟩ := (ib ρ g).at hA
    exact ⟨_, .id hA ha hb⟩
  | var _ l => exact fun ρ g => ⟨_, _, g _ _ l, .var⟩
  | vertex => exact fun ρ g => ⟨_, _, .base, .vertex⟩
  | point => exact fun ρ g => ⟨_, _, .fam, .point⟩
  | edge => exact fun ρ g => ⟨_, _, .id .base .vertex .vertex, .edge⟩
  | @rel _ _ _ p q _ r =>
    intro K ρ g
    obtain ⟨p', hp⟩ := ev_quote (I := I) (S := S) ρ p
    obtain ⟨q', hq⟩ := ev_quote (I := I) (S := S) ρ q
    obtain ⟨c, hc⟩ := hI.rel r ρ hp hq
    exact ⟨_, _, .id (.id .base .vertex .vertex) hp hq, .rel c hp hq hc⟩
  | over =>
    intro K ρ g
    refine ⟨_, _, .id .fam ?_ .point, .over⟩
    exact ev_transport (Z := T.unit _) (x' := star K) .edge .fam .point
  | pair _ _ _ _ iA iB ia ib =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨b', hb⟩ := (ib ρ g).at (Ev.inst (k := .ty) ha (hB.at a'))
    exact ⟨_, _, .sig hA hB, .pair ha hB hb⟩
  | fst _ _ _ iA iB is =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨s', hs⟩ := (is ρ g).at (.sig hA hB)
    exact ⟨_, _, hA, .fst hs⟩
  | snd _ _ _ iA iB is =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨s', hs⟩ := (is ρ g).at (.sig hA hB)
    exact ⟨_, _, Ev.inst (k := .ty) (.fst hs) (hB.at _), .snd hs⟩
  | refl _ _ iA ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨a', ha⟩ := (ia ρ g).at hA
    exact ⟨_, _, .id hA ha ha, .refl ha⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g
    obtain ⟨a', ha⟩ := (ia ρ g).at hA; obtain ⟨b', hb⟩ := (ib ρ g).at hA
    obtain ⟨p', hp⟩ := (ip ρ g).at (.id hA ha hb)
    obtain ⟨Z, hC⟩ := iC _ (g.extP hA ha p')
    have h₀ := Ev.sub (k := .ty) hC (side false _root_.id)
    have h₁ := Ev.sub (k := .ty) hC (side true _root_.id)
    rw [extP_left] at h₀; rw [extP_right] at h₁
    obtain ⟨d', hd⟩ := (id ρ g).at (Ev.inst₂ (k := .ty) ha (.refl ha) h₀)
    exact ⟨_, _, Ev.inst₂ (k := .ty) hb hp h₁, .J hp hC hd⟩
  | fstBeta _ _ _ _ iA iB ia ib =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨b', hb⟩ := (ib ρ g).at (Ev.inst (k := .ty) ha (hB.at a'))
    exact ⟨_, _, .id hA (EvM.cast (.fst (.pair ha hB hb)) (congrArg (Dv.mk X) (sfst_spair a' b')))
        ha,
      .fstBeta ha⟩
  | sndBeta _ _ _ _ iA iB ia ib =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    have hZ := Ev.inst (k := .ty) ha (hB.at a')
    obtain ⟨b', hb⟩ := (ib ρ g).at hZ
    exact ⟨_, _, .id hZ (ev_transport_kon hB (.fstBeta ha)
      (EvM.cast (.snd (.pair ha hB hb)) (ssnd_spair a' b'))) hb, .sndBeta hb⟩
  | pairEta _ _ _ iA iB is =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨s', hs⟩ := (is ρ g).at (.sig hA hB)
    obtain ⟨_, q, _, hq, _⟩ := ev_pairEta hA hB hs
    exact ⟨_, _, .id (.sig hA hB) (ev_eta hB hs) hs, hq⟩
  | jBeta _ _ _ _ iA ia iC id =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨Z, hC⟩ := iC _ (g.path hA ha (kon a'))
    have hZ := Ev.inst₂ (k := .ty) ha (.refl ha) hC
    obtain ⟨d', hd⟩ := (id ρ g).at hZ
    exact ⟨_, _, .id hZ (ev_J_refl hC (.refl ha) hd) hd, .jBeta hd⟩
  | triangle t o _ _ _ _ _ _ _ iA iB is =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨s', hs⟩ := (is ρ g).at (.sig hA hB)
    obtain ⟨rfl, rfl⟩ := o.resolve_left hT
    obtain ⟨q₀, q, h₀, hq, e⟩ := ev_pairEta hA hB hs
    cases e (hI.tP t)
    obtain ⟨r, hr, k⟩ := ev_triangle hA hB hs hq
    obtain ⟨b, hb, e⟩ := spair_eta s'
    have h : ∀ {t : Exp S .tm}, EvM I ρ t ⟨_, s'⟩ →
        EvM I ρ (Tm.at₂ (Tm.pairVars _) (.fst t) (.snd t)) ⟨_, s'⟩ := fun ht =>
      EvM.cast (Ev.inst₂ (k := .tm) (.fst ht) (EvM.cast (.snd ht) hb) (ev_pairVars hB _ _))
        (congrArg (Dv.mk _) e)
    refine ⟨_, _, EvT.cast ?_ k.symm, .triangle hq⟩
    exact .id (.id (.sig hA hB) (h (ev_eta hB hs)) (h hs)) hr h₀
  | pi _ _ _ iA iB =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    exact ⟨_, .pi hA hB⟩
  | lam _ _ _ _ iA iB ib =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := exists_lam fun f u => (ib _ (g.ext hA f u)).at (hB f u)
    exact ⟨_, _, .pi hA hB, .lam hA hφ⟩
  | app _ _ _ _ _ iA iB ih ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (ih ρ g).at (.pi hA hB); obtain ⟨a', ha⟩ := (ia ρ g).at hA
    exact ⟨_, _, Ev.inst (k := .ty) ha (hB.at a'), .app hφ ha⟩
  | lamBeta _ _ _ _ _ iA iB ib ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := exists_lam fun f u => (ib _ (g.ext hA f u)).at (hB f u)
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨b', hb⟩ := (ib _ (g.push hA a')).at (hB.at a')
    have k := hφ _root_.id (a'.val _root_.id)
    rw [ext_id] at k
    have e : sapp φ a' = ⟨_, b'⟩ := Ev.uniq (k := .tm) k hb
    exact ⟨_, _, .id (Ev.inst (k := .ty) ha (hB.at a')) (EvM.cast (.app (.lam hA hφ) ha) e)
      (Ev.inst (k := .tm) ha hb), .lamBeta ha hb⟩
  | fnExt _ _ _ _ _ _ iA iB i i' ih =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (i ρ g).at (.pi hA hB); obtain ⟨ψ, hψ⟩ := (i' ρ g).at (.pi hA hB)
    obtain ⟨η, hη⟩ := (ih ρ g).at (.pi hA (ev_homotopies hB hφ hψ))
    obtain ⟨q, hq, _⟩ := ev_fnExt hB hφ hψ hη
    exact ⟨_, _, .id (.pi hA hB) hφ hψ, hq⟩
  | @fnExtBeta _ _ B _ _ _ _ _ x _ _ _ _ _ _ _ _ iA iB i i' ih ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (i ρ g).at (.pi hA hB); obtain ⟨ψ, hψ⟩ := (i' ρ g).at (.pi hA hB)
    obtain ⟨η, hη⟩ := (ih ρ g).at (.pi hA (ev_homotopies hB hφ hψ))
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨q, hq, e⟩ := ev_fnExt hB hφ hψ hη
    cases e (hI.tF (.inl x))
    have hZ := Ev.inst (k := .ty) ha (hB.at a')
    obtain ⟨c, d, q, r, h₁, h₂, h₃, h₄, k⟩ := ev_valueAt hZ ha hφ hq
    have hw := EvM.cast (.app hη ha) h₃
    have hT : EvT I ρ _ _ :=
      .id (.id hZ (EvM.cast (.app hφ ha) h₁) (EvM.cast (.app hψ ha) h₂)) h₄ hw
    cases b : isB B with
    | false => exact ⟨_, _, EvT.cast hT k.symm, .fnExtBeta b hw⟩
    | true =>
      cases B with
      | base =>
        generalize Y.at' _root_.id (a'.val _root_.id) = Z at *
        cases Ev.uniq (k := .ty) hZ .base
        obtain ⟨w, e⟩ := Dv.of_ty k
        exact ⟨_, _, hT, .fnExtBetaT hw e⟩
      | _ => exact Bool.noConfusion b
  | @fnExtRefl _ A B f _ x _ _ _ _ _ iA iB i =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (i ρ g).at (.pi hA hB)
    have hη : EvM I ρ (Tm.reflFam A B f) ⟨_, skon φ⟩ := .lam hA fun f u =>
      EvM.cast (.refl (ev_appVar hφ f u)) (dv_val (kon _)).symm
    obtain ⟨q, hq, e⟩ := ev_fnExt hB hφ hφ hη
    cases (e (hI.tF (.inr x))).trans (sext_skon φ)
    exact ⟨_, _, .id (.id (.pi hA hB) hφ hφ) hq (.refl hφ), .fnExtRefl hφ⟩
  | fnExtEta _ x _ _ _ _ _ _ _ iA iB i i' ip =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (i ρ g).at (.pi hA hB); obtain ⟨ψ, hψ⟩ := (i' ρ g).at (.pi hA hB)
    obtain ⟨p', hp⟩ := (ip ρ g).at (.id (.pi hA hB) hφ hψ)
    obtain ⟨η, rfl⟩ := exists_sext p'
    obtain ⟨t⟩ := exists_etaTwists hB φ ψ
    obtain ⟨η', H, h, h'⟩ := exists_isUn t.t η
    obtain ⟨q, hq, e⟩ := ev_fnExt (A := _) hB hφ hψ (ev_values hA hB hφ hp h')
    cases e (hI.tF (.inl x))
    exact ⟨_, _, .id (.id (.pi hA hB) hφ hψ) hq hp, t.eta hp h⟩
  | @fnExtTriangle _ A B f f' p a _ x _ y _ _ _ _ _ _ _ _ iA iB i i' ip ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (i ρ g).at (.pi hA hB); obtain ⟨ψ, hψ⟩ := (i' ρ g).at (.pi hA hB)
    obtain ⟨p', hp⟩ := (ip ρ g).at (.id (.pi hA hB) hφ hψ)
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨η, rfl⟩ := exists_sext p'
    obtain ⟨t⟩ := exists_etaTwists hB φ ψ
    obtain ⟨η', H, h, h'⟩ := exists_isUn t.t η
    obtain ⟨q, hq, e⟩ := ev_fnExt (A := _) hB hφ hψ (ev_values hA hB hφ hp h')
    cases e (hI.tF (.inl x))
    have hZ := Ev.inst (k := .ty) ha (hB.at a')
    have hv := EvM.cast (ev_valueAt' (t' := f') hB ha hφ hq) (congrArg (fun w => Dv.mk _
      (mv (W := Y.at' _root_.id (a'.val _root_.id)) w)) (h' _root_.id (a'.val _root_.id)))
    exact ⟨_, _, .id (.id (.id hZ (.app hφ ha) (.app hψ ha)) hv (ev_valueAt' hB ha hφ hp))
      (ev_extEta hB ha hφ hψ h hq (t.eta hp h))
      (ev_extEtaBeta hA hB ha hφ hψ hp h' hq fun q => t.beta (hI.tE y) _ q), t.triangle hp ha⟩
  | fnExtReflTriangle _ x _ y _ _ _ _ _ _ iA iB i ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨φ, hφ⟩ := (i ρ g).at (.pi hA hB); obtain ⟨a', ha⟩ := (ia ρ g).at hA
    have hF := hI.tF (.inl x)
    exact ⟨_, _, .id (.id (ev_pathsAt hB hφ ha)
        (ev_valueAt_kon hB hφ ha (ev_fnExt_reflFam hF hA hB hφ))
          (ev_reflFam_app hA hφ ha))
      (ev_fnExtBeta (hI.tV y) hB _ _ (ev_reflFam_app hA hφ ha)) (ev_valueRuleRefl hF hA hB hφ ha),
        .fnExtReflTriangle (.app hφ ha)⟩
  | univ => exact fun ρ g => ⟨_, .univ⟩
  | el _ _ i =>
    intro K ρ g; obtain ⟨a', ha⟩ := (i ρ g).at .univ
    exact ⟨_, .el (EvM.cast ha (congrArg (Dv.mk _) (scode_val a').symm))⟩
  | code _ c _ iA =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g
    exact ⟨_, _, .univ, .code (hA.small c.isSmall) hA⟩
  | pack _ c _ _ iA ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨a', ha⟩ := (ia ρ g).at hA
    have h : X.fm.toPre.IsSmall := EvT.small hA c.isSmall
    exact ⟨_, _, .el (.code h hA), .pack h ha⟩
  | unpack _ c _ _ iA ix =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g
    have h : X.fm.toPre.IsSmall := EvT.small hA c.isSmall
    obtain ⟨x', hx⟩ := (ix ρ g).at (.el (.code h hA))
    exact ⟨_, _, hA, .unpack h hA hx⟩
  | unpackPack _ c _ _ iA ia =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨a', ha⟩ := (ia ρ g).at hA
    have h : X.fm.toPre.IsSmall := EvT.small hA c.isSmall
    exact ⟨_, _, .id hA (EvM.cast (.unpack h hA (.pack h ha))
      (congrArg (Dv.mk _) (sunpack_spack h a'))) ha, .unpackPack ha⟩
  | packUnpack _ c _ _ iA ix =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g
    have h : X.fm.toPre.IsSmall := EvT.small hA c.isSmall
    have hE := Ev.el (I := I) (.code h hA)
    obtain ⟨x', hx⟩ := (ix ρ g).at hE
    obtain ⟨q, hq, _⟩ := ev_packUnpack hA h hx
    exact ⟨_, _, .id hE (EvM.cast (.pack h (.unpack h hA hx))
      (congrArg (Dv.mk _) (spack_sunpack h x'))) hx, hq⟩
  | codeTriangle _ t c _ _ _ _ iA ix =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g
    have h : X.fm.toPre.IsSmall := EvT.small hA c.isSmall
    obtain ⟨x', hx⟩ := (ix ρ g).at (.el (.code h hA))
    obtain ⟨q, hq, e⟩ := ev_packUnpack hA h hx
    cases e (hI.tC t)
    obtain ⟨r, hr, k⟩ := ev_unpackEta hA h hx hq
    have hu := Ev.unpack h hA hx
    refine ⟨_, _, EvT.cast ?_ k.symm, .codeTriangle (.unpackPack hu)⟩
    refine .id (.id hA ?_ hu) hr (.unpackPack hu)
    exact EvM.cast (.unpack h hA (.pack h hu)) (congrArg (Dv.mk _) (sunpack_spack h _))
  | ua _ _ _ _ _ _ _ _ ia ib i₁ i₂ i₃ i₄ =>
    intro K ρ g
    obtain ⟨a', ha⟩ := (ia ρ g).at .univ; obtain ⟨b', hb⟩ := (ib ρ g).at .univ
    rw [← scode_val a'] at ha; rw [← scode_val b'] at hb
    obtain ⟨φ, h₁⟩ := (i₁ ρ g).at (ev_maps ha hb); obtain ⟨γ, h₂⟩ := (i₂ ρ g).at (ev_maps hb ha)
    obtain ⟨η, h₃⟩ := (i₃ ρ g).at (ev_retract ha h₁ h₂)
    obtain ⟨κ, h₄⟩ := (i₄ ρ g).at (ev_retract hb h₂ h₁)
    exact ⟨_, _, .id .univ ha hb, .ua ha hb h₁ h₂ h₃ h₄⟩
  | uaBeta _ _ _ _ _ _ _ _ _ ia ib i₁ i₂ i₃ i₄ ix =>
    intro K ρ g
    obtain ⟨a', ha⟩ := (ia ρ g).at .univ; obtain ⟨b', hb⟩ := (ib ρ g).at .univ
    rw [← scode_val a'] at ha; rw [← scode_val b'] at hb
    obtain ⟨φ, h₁⟩ := (i₁ ρ g).at (ev_maps ha hb); obtain ⟨γ, h₂⟩ := (i₂ ρ g).at (ev_maps hb ha)
    obtain ⟨η, h₃⟩ := (i₃ ρ g).at (ev_retract ha h₁ h₂)
    obtain ⟨κ, h₄⟩ := (i₄ ρ g).at (ev_retract hb h₂ h₁)
    obtain ⟨x', hx⟩ := (ix ρ g).at (.el ha)
    exact ev_uaBeta ha hb h₁ h₂ h₃ h₄ hx
  | isSet s => exact absurd s hS
  | nat => exact fun ρ g => ⟨_, .nat⟩
  | zero => exact fun ρ g => ⟨_, _, .nat, .zero⟩
  | succ _ _ i =>
    intro K ρ g
    obtain ⟨n', hn⟩ := (i ρ g).at .nat; obtain ⟨n, rfl⟩ := exists_num n'
    exact ⟨_, _, .nat, .succ hn⟩
  | natRec _ _ _ _ _ iC iz is i =>
    intro K ρ g
    obtain ⟨Y, hC⟩ := sound_fam g .nat iC
    obtain ⟨n', hn⟩ := (i ρ g).at .nat; obtain ⟨n, rfl⟩ := exists_num n'
    obtain ⟨x, hx⟩ := exists_rec g hC (iz ρ g) (fun g' => is _ g') hn
    exact ⟨_, x, Ev.inst (k := .ty) hn (hC.at _), hx⟩
  | zeroBeta _ _ _ _ iC iz is =>
    intro K ρ g
    obtain ⟨Y, hC⟩ := sound_fam g .nat iC
    have h₀ : EvT I ρ _ _ := Ev.inst (k := .ty) .zero (hC.at (num 0))
    obtain ⟨x, hx⟩ := (iz ρ g).at h₀
    exact ⟨_, _, .id h₀ (.natRec (fun _ => ⟨_, x⟩) .zero hx fun _ h => absurd h (by omega)) hx,
      .zeroBeta hx⟩
  | succBeta _ _ _ _ _ iC iz is i =>
    intro K ρ g
    obtain ⟨Y, hC⟩ := sound_fam g .nat iC
    obtain ⟨n', hn⟩ := (i ρ g).at .nat; obtain ⟨n, rfl⟩ := exists_num n'
    obtain ⟨x, hx⟩ := exists_rec g hC (iz ρ g) (fun g' => is _ g') (.succ hn)
    exact ⟨_, _, .id (Ev.inst (k := .ty) (.succ hn) (hC.at (num (n + 1)))) hx (ev_recSucc hn hx),
      .succBeta hx⟩
  | split _ _ _ _ _ _ iA iB iC ic is =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨s', hs⟩ := (is ρ g).at (.sig hA hB)
    obtain ⟨Z, hC⟩ := iC _ (g.push (.sig hA hB) s')
    obtain ⟨b, hb, e⟩ := spair_eta s'
    obtain ⟨c', hc⟩ := exists_case g hA hB ic (sfst s') b (by rw [e]; exact hC)
    exact ⟨_, _, Ev.inst (k := .ty) hs hC, .split hs (by rw [hb]; exact hc)⟩
  | splitBeta _ _ _ _ _ _ _ iA iB iC ic ia ib =>
    intro K ρ g; obtain ⟨X, hA⟩ := iA ρ g; obtain ⟨Y, hB⟩ := sound_fam g hA iB
    obtain ⟨a', ha⟩ := (ia ρ g).at hA
    obtain ⟨b', hb⟩ := (ib ρ g).at (Ev.inst (k := .ty) ha (hB.at a'))
    obtain ⟨Z, hC⟩ := iC _ (g.push (.sig hA hB) (spair Y a' b'))
    obtain ⟨c', hc⟩ := exists_case g hA hB ic a' b' hC
    have hx : ∀ A B C, EvM I ρ (.split A B C _ (.pair _ _ _)) ⟨Z, c'⟩ := fun _ _ _ =>
      .split (.pair ha hB hb) (by rw [ssnd_spair, sfst_spair]; exact hc)
    exact ⟨_, _, .id (Ev.inst (k := .ty) (.pair ha hB hb) hC) (hx _ _ _)
      (Ev.inst₂ (k := .tm) ha hb hc), .splitBeta (hx _ _ _)⟩

end ComputationalPaths.DependentPath.Corner
