/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Evaluation

/-!
# Values are stable under change of stage

`Ev.sub`: if `t` has the value `v`, then it has the restricted value in the restricted
environment.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

theorem Dv.mk_congr {X X' : T.{u} K} {a : Sec X.fm.toPre} {a' : Sec X'.fm.toPre} (h : X = X')
    (k : HEq a a') : Dv.mk X a = ⟨X', a'⟩ := by subst h; cases k; rfl

theorem spair_sub {X : T.{u} K} {Y : TFam X} (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) (f : L → K)
    {b' : Sec ((Y.sub f).at' id ((a.sub f).val id)).fm.toPre}
    (h : Dv.mk _ b' = Dv.sub ⟨_, b⟩ f) :
    (spair Y a b).sub f = spair (X := X.sub f) (Y.sub f) (a.sub f) b' := by
  have h₁ : (spair Y a b).val f = (⟨a.val f, b'.val id⟩ : (X.sig Y).fm.fam f) := by
    refine Fam.pair_ext (a.res f id) (eq_of_heq
        ((cast_heq _ _).trans ((Y.fam.rs_heq f rfl _).trans ?_)))
    have k : HEq ((Dv.mk _ b').el.val id) ((Dv.sub ⟨_, b⟩ f).el.val id) := by rw [h]
    exact (heq_of_eq (b.res f id)).trans k.symm
  refine Sec.ext (h₁.trans ?_)
  exact ((X.sig Y).fm.res_id (x := f) _).symm

theorem exists_restr {X : T.{u} K} {Y : TFam X} (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) (f : L → K) :
    ∃ b' : Sec ((Y.sub f).at' id ((a.sub f).val id)).fm.toPre, Dv.mk _ b' = Dv.sub ⟨_, b⟩ f := by
  have h : (Y.sub f).at' id ((a.sub f).val id) = (Y.at' id (a.val id)).sub f :=
    (congrArg (Y.at' f) (a.res f id).symm).trans (Y.nat f id _)
  exact ⟨cast (congrArg (fun Z : T L => Sec Z.fm.toPre) h.symm) (b.sub f),
    Dv.mk_congr h (cast_heq _ _)⟩

theorem cons_sub (v : Dv.{u} K) (ρ : Env.{u} K) (f : L → K) :
    Env.sub (cons v ρ) f = cons (v.sub f) (ρ.sub f) := by funext i; cases i <;> rfl

theorem ext_sub (ρ : Env.{u} K) (X : T.{u} K) (f : L → K) (a : X.el f) (g : M → L) :
    (ext ρ X f a).sub g = ext ρ X (f ∘ g) (X.fm.res g a) := by
  funext i
  cases i with
  | zero => exact ((X.sub f).dv_sub a g)
  | succ i => rfl

theorem extP_sub (ρ : Env.{u} K) {X : T.{u} K} {a b : Sec X.fm.toPre}
    (p : Sec (X.path a b).fm.toPre) (f : L → K) :
    (extP ρ p).sub (up f) = extP (X := X.sub f) (a := a.sub f) (b := b.sub f) (ρ.sub f)
    (p.sub f) := by
  funext i
  rcases i with _ | _ | i <;> rfl

set_option maxHeartbeats 1000000 in
/-- **Values restrict.** -/
theorem Ev.sub {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {v : Val K k} (h : Ev I ρ t v) :
    ∀ {L : St} (f : L → K), Ev I (ρ.sub f) t (v.sub f) := by
  induction h with
  | base => intro L f; exact .base
  | fam => intro L f; exact .fam
  | @sig K ρ A B X Y _ hB iA iB =>
    intro L f
    exact Ev.sig (X := X.sub f) (Y := Y.sub f) (iA f) fun g u => hB (f ∘ g) u
  | @pi K ρ A B X Y _ hB iA iB =>
    intro L f
    exact Ev.pi (X := X.sub f) (Y := Y.sub f) (iA f) fun g u => hB (f ∘ g) u
  | @id K ρ A a b X a' b' _ _ _ iA ia ib =>
    intro L f; exact Ev.id (X := X.sub f) (a' := a'.sub f) (b' := b'.sub f) (iA f) (ia f) (ib f)
  | univ => intro L f; exact .univ
  | @el K ρ a A _ ia => intro L f; exact Ev.el (A := A.sub f) (ia f)
  | var => intro L f; exact .var
  | @vertex K ρ a =>
    intro L f
    exact Ev.vertex (I := I) (ρ := ρ.sub f) (a := a)
  | point => intro L f; exact .point
  | @edge K ρ a b e => intro L f; exact Ev.edge (I := I) (ρ := ρ.sub f) (e := e)
  | @rel K ρ a b p q p' q' c _ _ e ip iq =>
    intro L f
    refine Ev.rel (p' := p'.sub f) (q' := q'.sub f) (c.sub f) (ip f) (iq f) ?_
    refine (congrArg (fun z => z.1.1) (c.res f _root_.id)).symm.trans ?_
    refine (congrArg ((I.base K).fm.res (up (up f))) e).trans ?_
    exact congrArg ULift.up (I.B.res_res _ _ _)
  | over => intro L f; exact .over
  | @refl K ρ a X a' _ ia => intro L f; exact Ev.refl (X := X.sub f) (a' := a'.sub f) (ia f)
  | @pair K ρ B a b X Y a' b' _ hB _ ia iB ib =>
    intro L f
    obtain ⟨b'', h⟩ := exists_restr a' b' f
    have j : Ev (k := .tm) I (ρ.sub f) b ⟨_, b''⟩ :=
      (congrArg (Ev (k := .tm) I (ρ.sub f) b) h).mpr (ib f)
    have := Ev.pair (X := X.sub f) (Y := Y.sub f) (a' := a'.sub f) (ia f) (fun g u =>
        hB (f ∘ g) u) j
    exact (congrArg (fun z : Sec ((X.sig Y).sub f).fm.toPre =>
      Ev (k := .tm) I (ρ.sub f) (.pair B a b) ⟨(X.sig Y).sub f, z⟩) (spair_sub a' b' f h)).mpr this
  | @fst K ρ s X Y s' _ i =>
    intro L f; exact Ev.fst (X := X.sub f) (Y := Y.sub f) (s' := s'.sub f) (i f)
  | @snd K ρ s X Y s' _ i =>
    intro L f
    have := Ev.snd (X := X.sub f) (Y := Y.sub f) (s' := s'.sub f) (i f)
    rw [← ssnd_sub] at this; exact this
  | @J K ρ C a d b p X a' b' p' Z d' _ _ _ ip iC id =>
    intro L f
    refine Ev.J (X := X.sub f) (a' := a'.sub f) (b' := b'.sub f) (p' := p'.sub f)
      (Z := Z.sub (up f)) (d' := d'.sub f) (ip f) ?_ (id f)
    rw [← extP_sub]; exact iC (up f)
  | @fstBeta K ρ B a b X a' _ ia =>
    intro L f; exact Ev.fstBeta (X := X.sub f) (a' := a'.sub f) (ia f)
  | @sndBeta K ρ B a b X b' _ ib =>
    intro L f; exact Ev.sndBeta (X := X.sub f) (b' := b'.sub f) (ib f)
  | @jBeta K ρ C a d X d' _ ib =>
    intro L f; exact Ev.jBeta (X := X.sub f) (d' := d'.sub f) (ib f)
  | pairEta e _ i => intro L f; exact .pairEta e (i f)
  | @pairEtaT K ρ a b s c d s₀ s₁ q _ i =>
    intro L f
    exact Ev.pairEtaT (c := c.sub f) (d := d.sub f) (s₀ := s₀.sub f) (s₁ := s₁.sub f)
      (q := q.sub f) (i f)
  | @triangle K ρ A Y B h s W a b q _ i =>
    intro L f
    exact Ev.triangle (W := W.sub f) (a := a.sub f) (b := b.sub f) (q := q.sub f) (i f)
  | @lam K ρ A B b X Y φ _ hb iA ib =>
    intro L f
    exact Ev.lam (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (iA f) fun g u => hb (f ∘ g) u
  | @app K ρ g a X Y φ a' _ _ ih ia =>
    intro L f
    have := Ev.app (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (a' := a'.sub f) (ih f) (ia f)
    rw [← sapp_sub] at this; exact this
  | @lamBeta K ρ b a v X b' _ _ ia ib =>
    intro L f
    have j := ib f
    rw [cons_sub] at j
    exact Ev.lamBeta (X := X.sub f) (b' := b'.sub f) (ia f) j
  | @fnExt K ρ A B g g' h X Y φ ψ η e _ _ _ i i' ih =>
    intro L f
    exact Ev.fnExt (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (ψ := ψ.sub f) (η := η.sub f)
      e (i f) (i' f) (ih f)
  | @fnExtT K ρ A a b g g' h X c d φ ψ η _ _ _ i i' ih =>
    intro L f
    exact Ev.fnExtT (X := X.sub f) (c := c.sub f) (d := d.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
      (η := η.sub f) (i f) (i' f) (ih f)
  | @fnExtBeta K ρ A B g g' h a W c d q e _ i =>
    intro L f
    exact Ev.fnExtBeta (W := W.sub f) (c := c.sub f) (d := d.sub f) (q := q.sub f) e (i f)
  | @fnExtBetaT K ρ A g g' h a c d q r s w _ e i =>
    intro L f
    exact Ev.fnExtBetaT (c := c.sub f) (d := d.sub f) (q := q.sub f) (r := r.sub f) (s := s.sub f)
      (w := w.sub f) (i f) (congrArg (Dv.sub · f) e)
  | @fnExtRefl K ρ A B g W φ _ i =>
    intro L f; exact Ev.fnExtRefl (W := W.sub f) (φ := φ.sub f) (i f)
  | @fnExtEta K ρ A B g g' p X Y φ ψ η' η H e _ h i =>
    intro L f
    exact Ev.fnExtEta (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
      (η' := η'.sub f) (η := η.sub f) (H := H.sub f) e (i f) (h.sub f)
  | @fnExtEtaT K ρ A g g' p X φ ψ η' η H _ h i =>
    intro L f
    exact Ev.fnExtEtaT (X := X.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
      (η' := η'.sub f) (η := η.sub f) (H := H.sub f) (i f) (h.sub f)
  | @fnExtTriangle K ρ A B g g' p a X Y φ ψ η a' e _ _ i j =>
    intro L f
    refine (congrArg (Ev (k := .tm) I (ρ.sub f) (.fnExtTriangle A B g g' p a)) ?_).mpr
      (Ev.fnExtTriangle (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
        (η := η.sub f) (a' := a'.sub f) e (i f) (j f))
    exact tri_at ((Twists.one (pathFam Y φ ψ)).at_sec a' f)
      (sapp_sub η a' f)
  | @fnExtTriangleT K ρ A g g' p a X φ ψ η a' _ _ i j =>
    intro L f
    refine (congrArg (Ev (k := .tm) I (ρ.sub f) (.fnExtTriangle A .base g g' p a)) ?_).mpr
      (Ev.fnExtTriangleT (X := X.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
        (η := η.sub f) (a' := a'.sub f) (i f) (j f))
    exact tri_at (((I.bt I.tE K).twists φ ψ).at_sec a' f)
      (sapp_sub η a' f)
  | @fnExtReflTriangle K ρ A B g a W c _ i =>
    intro L f
    refine (congrArg (Ev (k := .tm) I (ρ.sub f) (.fnExtReflTriangle A B g a)) ?_).mpr
      (Ev.fnExtReflTriangle (W := W.sub f) (c := c.sub f) (i f))
    exact units_un_kon_sub c f
  | @code K ρ A X h _ i => intro L f; exact Ev.code (X := X.sub f) (h.sub f) (i f)
  | @pack K ρ A a X h a' _ i =>
    intro L f; exact Ev.pack (X := X.sub f) (h.sub f) (a' := a'.sub f) (i f)
  | @unpack K ρ A a X h a' _ _ i j =>
    intro L f; exact Ev.unpack (X := X.sub f) (h.sub f) (x' := a'.sub f) (i f) (j f)
  | @unpackPack K ρ A a X a' _ i =>
    intro L f; exact Ev.unpackPack (X := X.sub f) (a' := a'.sub f) (i f)
  | @packUnpack K ρ A x X x' e _ i =>
    intro L f; exact Ev.packUnpack (X := X.sub f) (x' := x'.sub f) e (i f)
  | @packUnpackT K ρ a b x c d h x' _ _ _ i j k =>
    intro L f
    exact Ev.packUnpackT (c := c.sub f) (d := d.sub f) (h.sub f) (x' := x'.sub f) (i f) (j f) (k f)
  | @codeTriangle K ρ A x W a b q _ i =>
    intro L f
    exact Ev.codeTriangle (W := W.sub f) (a := a.sub f) (b := b.sub f) (q := q.sub f) (i f)
  | @ua K ρ a b g g' h h' A B φ γ η κ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
    intro L f
    have := Ev.ua (A := A.sub f) (B := B.sub f) (φ := φ.sub f) (γ := γ.sub f) (η := η.sub f)
      (κ := κ.sub f) (i₁ f) (i₂ f) (i₃ f) (i₄ f) (i₅ f) (i₆ f)
    rw [← sQi_sub] at this
    exact (congrArg (Ev (k := .tm) I (ρ.sub f) (.ua a b g g' h h'))
      ((sQi φ γ η κ).uaS_sub f)).mpr this
  | @uaBeta K ρ a b g g' h h' x A B φ γ η κ x' _ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ i₇ =>
    intro L f
    have := Ev.uaBeta (A := A.sub f) (B := B.sub f) (φ := φ.sub f) (γ := γ.sub f) (η := η.sub f)
      (κ := κ.sub f) (x' := x'.sub f) (i₁ f) (i₂ f) (i₃ f) (i₄ f) (i₅ f) (i₆ f) (i₇ f)
    exact (congrArg (Ev (k := .tm) I (ρ.sub f) (.uaBeta a b g g' h h' x))
      (strp_congr ((sQi φ γ η κ).uaZ_sub x' f))).mpr this
  | nat => intro L f; exact .nat
  | zero => intro L f; exact .zero
  | succ _ i => intro L f; exact .succ (i f)
  | natRec r _ _ _ i iz is =>
    intro L f
    refine .natRec (fun i => (r i).sub f) (i f) (iz f) fun i h => ?_
    have := is i h f
    rwa [cons_sub, cons_sub] at this
  | @zeroBeta K ρ C z s X z' _ i =>
    intro L f; exact Ev.zeroBeta (X := X.sub f) (z' := z'.sub f) (i f)
  | @succBeta K ρ C z s t X x _ i =>
    intro L f; exact Ev.succBeta (X := X.sub f) (x := x.sub f) (i f)
  | @split K ρ A B C c s v X Y s' _ _ is ic =>
    intro L f
    have := ic f
    rw [cons_sub, cons_sub, ssnd_sub] at this
    exact Ev.split (X := X.sub f) (Y := Y.sub f) (s' := s'.sub f) (is f) this
  | @splitBeta K ρ A B C c a b X x _ i =>
    intro L f; exact Ev.splitBeta (X := X.sub f) (x := x.sub f) (i f)

end ComputationalPaths.DependentPath.Corner
