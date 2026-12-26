/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Evaluation

/-!
# A term has at most one value

`Ev.uniq`: two values of an expression in the same environment are equal.  This needs types that
remember their form (`Forms.lean`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

theorem scode_inj {A B : Fm.{u} K} (h : Dv.mk (T.univ K) (scode A) = ⟨T.univ K, scode B⟩) : A = B :=
  congrArg (fun s : Sec (T.univ.{u} K).fm.toPre => s.val id) (Dv.inj h)

theorem Pts.fam_inj {X Z : T.{u} K} {c d c' d' : Pts X Z} (h : c.fam d = c'.fam d') :
    c = c' ∧ d = d' := by
  have k : ∀ {L : St} (x : L → K) (u : X.el x), c.at' x u = c'.at' x u ∧ d.at' x u =
      d'.at' x u := by
    intro L x u
    have a := congrArg (fun F : TFam X => F.at' x u) h
    obtain ⟨-, a₁, a₂⟩ := T.path_inj (X := Z.sub x) (X' := Z.sub x)
      (a := Z.fm.sec (f := x) (c.at' x u)) (b := Z.fm.sec (f := x) (d.at' x u))
      (a' := Z.fm.sec (f := x) (c'.at' x u)) (b' := Z.fm.sec (f := x) (d'.at' x u)) a
    have q : ∀ {p q : Z.el x}, Z.fm.sec (f := x) p = Z.fm.sec (f := x) q → p = q := fun {p q} h =>
      (Z.fm.res_id p).symm.trans
        ((congrArg (fun s : Sec (Z.fm.toPre.sub x) => s.val id) h).trans (Z.fm.res_id q))
    exact ⟨q (eq_of_heq a₁), q (eq_of_heq a₂)⟩
  rcases c with ⟨c, _⟩; rcases c' with ⟨c', _⟩; rcases d with ⟨d, _⟩; rcases d' with ⟨d', _⟩
  obtain rfl : @c = @c' := by funext L x u; exact (k x u).1
  obtain rfl : @d = @d' := by funext L x u; exact (k x u).2
  exact ⟨rfl, rfl⟩

theorem Dv.sig_ind {X X' : T.{u} K} {Y : TFam X} {Y' : TFam X'} {a : Sec (X.sig Y).fm.toPre}
    {b : Sec (X'.sig Y').fm.toPre} (h : Dv.mk _ a = ⟨_, b⟩)
    {P : (X' : T.{u} K) → (Y' : TFam X') → Sec (X'.sig Y').fm.toPre → Prop} (k : P X Y a) :
    P X' Y' b := by
  obtain ⟨rfl, e⟩ := T.sig_inj (congrArg Dv.ty h); cases e; cases Dv.inj h; exact k
theorem Dv.pi_ind {X X' : T.{u} K} {Y : TFam X} {Y' : TFam X'} {a : Sec (X.pi Y).fm.toPre}
    {b : Sec (X'.pi Y').fm.toPre} (h : Dv.mk _ a = ⟨_, b⟩)
    {P : (X' : T.{u} K) → (Y' : TFam X') → Sec (X'.pi Y').fm.toPre → Prop} (k : P X Y a) :
    P X' Y' b := by
  obtain ⟨rfl, e⟩ := T.pi_inj (congrArg Dv.ty h); cases e; cases Dv.inj h; exact k
theorem Dv.path_ind {X X' : T.{u} K} {a b : Sec X.fm.toPre} {a' b' : Sec X'.fm.toPre}
    {p : Sec (X.path a b).fm.toPre} {q : Sec (X'.path a' b').fm.toPre} (h : Dv.mk _ p = ⟨_, q⟩)
    {P : (X' : T.{u} K) → (a' b' : Sec X'.fm.toPre) → Sec (X'.path a' b').fm.toPre → Prop}
    (k : P X a b p) : P X' a' b' q := by
  obtain ⟨rfl, e, e'⟩ := T.path_inj (congrArg Dv.ty h)
  cases e; cases e'; cases Dv.inj h; exact k

theorem pathT_congr {X : T.{u} K} (t : Act X.fm) {a b a' b' : Sec X.fm.toPre}
    {p : Sec (X.path a b).fm.toPre} {q : Sec (X.path a' b').fm.toPre} (h : Dv.mk _ p = ⟨_, q⟩) :
    Dv.mk _ (t.pathT p) = ⟨_, t.pathT q⟩ := by
  obtain ⟨-, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

set_option maxHeartbeats 1000000 in
/-- **A term has at most one value.** -/
theorem Ev.uniq {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {v : Val K k} (h : Ev I ρ t v) :
    ∀ {w : Val K k}, Ev I ρ t w → v = w := by
  induction h with
  | base => intro w h; cases h; rfl
  | fam => intro w h; cases h; rfl
  | sig _ _ iA iB =>
    intro w h; cases h with | sig hA hB =>
    cases iA hA
    exact congrArg _ (TFam.ext fun f u => iB f u (hB f u))
  | pi _ _ iA iB =>
    intro w h; cases h with | pi hA hB =>
    cases iA hA
    exact congrArg _ (TFam.ext fun f u => iB f u (hB f u))
  | id _ _ _ iA ia ib =>
    intro w h; cases h with | id hA ha hb =>
    cases iA hA; cases Dv.inj (ia ha); cases Dv.inj (ib hb); rfl
  | univ => intro w h; cases h; rfl
  | el _ i => intro w h; cases h with | el h => cases scode_inj (i h); rfl
  | var => intro w h; cases h; rfl
  | vertex => intro w h; cases h; rfl
  | point => intro w h; cases h; rfl
  | edge => intro w h; cases h; rfl
  | rel c _ _ e i j =>
    intro w h; cases h with | rel c' h₁ h₂ e' =>
    cases Dv.inj (i h₁); cases Dv.inj (j h₂)
    exact congrArg (Dv.mk _) (Sec.ext (Subtype.ext (Subtype.ext (e.trans e'.symm))))
  | over => intro w h; cases h; rfl
  | refl _ i => intro w h; cases h with | refl h => cases i h; rfl
  | pair _ _ _ ia iB ib =>
    intro w h; cases h with | @pair _ _ _ _ _ _ Y' _ _ ha hB hb =>
    cases ia ha
    cases (TFam.ext fun f u => iB f u (hB f u) : _ = Y')
    cases Dv.inj (ib hb); rfl
  | fst _ i =>
    intro w h; cases h with | fst h =>
    exact Dv.sig_ind (i h) (P := fun X Y s => _ = Dv.mk X (sfst s)) rfl
  | snd _ i =>
    intro w h; cases h with | snd h =>
    exact Dv.sig_ind (i h) (P := fun X Y s => _ = ssnd s) rfl
  | @J K ρ C _ _ _ _ _ _ _ _ _ _ _ _ _ ip iC id =>
    intro w h; cases h with | @J _ _ _ _ _ _ _ _ _ _ p' Z' d'' hp hC hd =>
    exact str_congr (iC (Dv.path_ind (ip hp).symm
      (P := fun X a b p => Ev (k := .ty) I (extP ρ p) C Z') hC)) (id hd)
  | fstBeta _ i => intro w h; cases h with | fstBeta h => cases i h; rfl
  | sndBeta _ i => intro w h; cases h with | sndBeta h => cases i h; rfl
  | jBeta _ i => intro w h; cases h with | jBeta h => cases i h; rfl
  | pairEta e _ i =>
    intro w h; cases h with
    | pairEta _ h => exact i h
    | pairEtaT h => exact Bool.noConfusion e
  | pairEtaT _ i =>
    intro w h; cases h with
    | pairEta e h => exact Bool.noConfusion e
    | pairEtaT h =>
      have a := i h
      obtain ⟨b, e, e'⟩ := T.path_inj (congrArg Dv.ty a)
      obtain ⟨b, -⟩ := T.sig_inj b
      obtain ⟨-, b, b'⟩ := T.path_inj b
      cases b; cases b'; cases e; cases e'; cases Dv.inj a; rfl
  | triangle _ i =>
    intro w h; cases h with | triangle h =>
    exact Dv.path_ind (i h) (P := fun X a b p => _ = unm p) rfl
  | lam _ _ iA ib =>
    intro w h; cases h with | @lam _ _ _ _ _ _ Y' φ' hA hb =>
    cases iA hA
    cases (TFam.ext fun f u => congrArg Dv.ty (ib f u (hb f u)) : _ = Y')
    refine congrArg (Dv.mk _) (Sec.ext (Subtype.ext ?_))
    funext L f u
    exact (sapp_at _ _ f u).trans ((T.dv_inj (ib f u (hb f u))).trans (sapp_at φ' _ f u).symm)
  | @app K ρ _ _ X Y φ a' _ _ i j =>
    intro w h; cases h with | @app _ _ _ _ _ _ _ a'' h h' =>
    exact Dv.pi_ind (i h) (P := fun X' Y' φ' => ∀ a'' : Sec X'.fm.toPre,
      Dv.mk X a' = ⟨X', a''⟩ → sapp φ a' = sapp φ' a'') (fun a'' e => by
          cases Dv.inj e; rfl) _ (j h')
  | lamBeta _ _ i j =>
    intro w h; cases h with | lamBeta h h' => cases i h; cases j h'; rfl
  | @fnExt K ρ _ _ _ _ _ X Y φ ψ η e _ _ _ i₁ i₂ i₃ =>
    intro w h; cases h with
    | fnExtT _ _ _ => exact Bool.noConfusion e
    | fnExt e h₁ h₂ h₃ =>
      exact Dv.pi_ind (i₁ h₁) (P := fun X' Y' φ' => ∀ (ψ' : Sec (X'.pi Y').fm.toPre)
        (η' : Sec (X'.pi (pathFam Y' φ' ψ')).fm.toPre), Dv.mk _ ψ = ⟨_, ψ'⟩ →
        Dv.mk _ η = ⟨_, η'⟩ → Dv.mk ((X.pi Y).path φ ψ) (sext η) = ⟨(X'.pi Y').path φ' ψ', sext η'⟩)
        (fun ψ' η' e e' => by cases Dv.inj e; cases Dv.inj e'; rfl) _ _ (i₂ h₂) (i₃ h₃)
  | fnExtT _ _ _ i₁ i₂ i₃ =>
    intro w h; cases h with
    | fnExt e _ _ _ => exact Bool.noConfusion e
    | fnExtT h₁ h₂ h₃ =>
      have a := i₁ h₁
      obtain ⟨rfl, b⟩ := T.pi_inj (congrArg Dv.ty a)
      obtain ⟨rfl, rfl⟩ := Pts.fam_inj (eq_of_heq b)
      cases Dv.inj a; cases Dv.inj (i₂ h₂); cases Dv.inj (i₃ h₃); rfl
  | fnExtBeta e _ i =>
    intro w h; cases h with
    | fnExtBetaT _ _ => exact Bool.noConfusion e
    | fnExtBeta _ h => exact Dv.path_ind (i h) (P := fun X a b p => _ = unm p) rfl
  | fnExtBetaT _ e i =>
    intro w h; cases h with
    | fnExtBeta e _ => exact Bool.noConfusion e
    | fnExtBetaT h e' =>
      obtain ⟨-, b, b'⟩ := T.path_inj (congrArg Dv.ty (i h))
      cases b; cases b'; cases Dv.inj (i h)
      obtain ⟨-, b, b'⟩ := T.path_inj (congrArg Dv.ty (e.symm.trans e'))
      cases b; cases b'; cases Dv.inj (e.symm.trans e'); rfl
  | fnExtRefl _ i => intro w h; cases h with | fnExtRefl h => cases i h; rfl
  | @fnExtEta K ρ A B f f' p X Y φ ψ η' η H e _ k i =>
    intro w h; cases h with
    | fnExtEtaT _ _ => exact Bool.noConfusion e
    | fnExtEta _ h k' =>
      obtain ⟨a, a₁, a₂⟩ := T.path_inj (congrArg Dv.ty (i h))
      obtain ⟨rfl, b⟩ := T.pi_inj a
      cases b; cases a₁; cases a₂
      obtain rfl := sext_inj (Dv.inj (i h))
      exact k.uniq k'
  | @fnExtEtaT K ρ A f f' p X φ ψ η' η H _ k i =>
    intro w h; cases h with
    | fnExtEta e _ _ => exact Bool.noConfusion e
    | @fnExtEtaT _ _ _ _ _ _ X' φ' ψ' κ' κ J h k' =>
      obtain ⟨a, a₁, a₂⟩ := T.path_inj (congrArg Dv.ty (i h))
      obtain ⟨rfl, -⟩ := T.pi_inj a
      cases a₁; cases a₂
      obtain rfl := sext_inj (Dv.inj (i h))
      exact k.uniq k'
  | @fnExtTriangle K ρ A B f f' p a X Y φ ψ η a' e _ _ i j =>
    intro w h; cases h with
    | fnExtTriangleT _ _ => exact Bool.noConfusion e
    | fnExtTriangle _ h h' =>
      obtain ⟨a, a₁, a₂⟩ := T.path_inj (congrArg Dv.ty (i h))
      obtain ⟨rfl, b⟩ := T.pi_inj a
      cases b; cases a₁; cases a₂
      obtain rfl := sext_inj (Dv.inj (i h))
      cases Dv.inj (j h'); rfl
  | @fnExtTriangleT K ρ A f f' p a X φ ψ η a' _ _ i j =>
    intro w h; cases h with
    | fnExtTriangle e _ _ => exact Bool.noConfusion e
    | fnExtTriangleT h h' =>
      obtain ⟨a, a₁, a₂⟩ := T.path_inj (congrArg Dv.ty (i h))
      obtain ⟨rfl, -⟩ := T.pi_inj a
      cases a₁; cases a₂
      obtain rfl := sext_inj (Dv.inj (i h))
      cases Dv.inj (j h'); rfl
  | fnExtReflTriangle _ i =>
    intro w h; cases h with | fnExtReflTriangle h => cases i h; rfl
  | code _ _ i => intro w h; cases h with | code h h' => cases i h'; rfl
  | pack _ _ i => intro w h; cases h with | pack h h' => cases i h'; rfl
  | unpack _ _ _ i j =>
    intro w h; cases h with | unpack h h' h'' => cases i h'; cases Dv.inj (j h''); rfl
  | unpackPack _ i => intro w h; cases h with | unpackPack h => cases i h; rfl
  | packUnpack e _ i =>
    intro w h; cases h with
    | packUnpackT _ _ _ _ => exact Bool.noConfusion e
    | packUnpack _ h => cases i h; rfl
  | packUnpackT _ _ _ _ i₁ i₂ i₃ =>
    intro w h; cases h with
    | packUnpack e _ => exact Bool.noConfusion e
    | packUnpackT _ h₁ h₂ h₃ =>
      cases Dv.inj (i₁ h₁); cases Dv.inj (i₂ h₂); cases Dv.inj (i₃ h₃); rfl
  | codeTriangle _ i =>
    intro w h; cases h with | codeTriangle h =>
    exact Dv.path_ind (i h) (P := fun X a b p => _ = unm p) rfl
  | ua _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
    intro w h; cases h with | ua h₁ h₂ h₃ h₄ h₅ h₆ =>
    cases scode_inj (i₁ h₁); cases scode_inj (i₂ h₂)
    cases Dv.inj (i₃ h₃); cases Dv.inj (i₄ h₄); cases Dv.inj (i₅ h₅); cases Dv.inj (i₆ h₆); rfl
  | uaBeta _ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ i₇ =>
    intro w h; cases h with | uaBeta h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    cases scode_inj (i₁ h₁); cases scode_inj (i₂ h₂)
    cases Dv.inj (i₃ h₃); cases Dv.inj (i₄ h₄); cases Dv.inj (i₅ h₅); cases Dv.inj (i₆ h₆)
    cases Dv.inj (i₇ h₇); rfl
  | nat => intro w h; cases h; rfl
  | zero => intro w h; cases h; rfl
  | succ _ i => intro w h; cases h with | succ h => cases num_inj (i h); rfl
  | @natRec K ρ C z s t n r _ _ _ i iz is =>
    intro w h; cases h with | natRec r' h hz hs =>
    cases num_inj (i h)
    have : ∀ j, j ≤ n → r j = r' j := by
      intro j
      induction j with
      | zero => exact fun _ => iz hz
      | succ j ih => exact fun h => is j h (by rw [ih (by omega)]; exact hs j h)
    exact this n le_rfl
  | zeroBeta _ i => intro w h; cases h with | zeroBeta h => cases i h; rfl
  | succBeta _ i => intro w h; cases h with | succBeta h => cases i h; rfl
  | @split K ρ _ _ _ c _ _ _ _ _ _ _ is ic =>
    intro w h; cases h with | split h h' =>
    exact ic (Dv.sig_ind (is h).symm
      (P := fun X Y s => Ev (k := .tm) I (cons (ssnd s) (cons ⟨X, sfst s⟩ ρ)) c w) h')
  | splitBeta _ i => intro w h; cases h with | splitBeta h => cases i h; rfl

end ComputationalPaths.DependentPath.Corner
