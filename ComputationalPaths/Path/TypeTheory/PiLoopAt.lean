/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PiLoops

/-!
# A loop with a given value at one point

The first step of `OrdinaryPiStrong.lean`.  Let `S` be the Pi-type of a family `B` over `A` and `a`
a point of it with the value `b`.  For every loop `h` of `b` there is a family `R` of loops of `a`,
one for each point `z` of `A`, such that the value of `R z` at `z` is the loop `h z`, up to
conjugation with a cell that does not depend on `h` (`PiOver.exists_conj_loop`).  The values of `R
z` at other points are not known.

The proof takes the Pi-type `M` of a tagged family (`PiLoops.lean`): the functions `m` whose value
at `z` is identified with a given point `u`.  The section `b` gives such a function for each `u`
near `b z`.  The space of these `u` is contractible, so the functions for `(b z, refl)` and `(b z, h
z)` are connected by a path in `M` that comes from this space.  The loop `h` connects them in a
second way, by extensionality.  The two paths together give a loop, and the identifications give its
value at `z`.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

variable {J A B : C} {g : A ⟶ J} [IsFib g] {f : B ⟶ A} [IsFib f]

/-- **A loop with a given value at one point**: for every loop `h` of the value `b` of `a`, a
family of loops of `a` whose diagonal is `h`, up to conjugation with a cell that does not depend on
`h`. -/
theorem PiOver.exists_conj_loop (hC : HasPi C) (S : PiOver (𝟙 J) g g (𝟙 A) f)
    (sq : IsPullback g (𝟙 A) (𝟙 J) g) (a : J ⟶ S.E)
    (l : (g ≫ a) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g) {b : A ⟶ B} (eb : S.app (g ≫ a) (𝟙 A) l = b) :
    ∃ d : Cell f b (S.app (g ≫ a) (𝟙 A) l), ∀ h : Cell f b b, ∃ R : Cell S.e (g ≫ a) (g ≫ a),
      S.appCell sq R (𝟙 A) l l = d.symm ◇ h ◇ d := by
  have hb : b ≫ f = 𝟙 A := by
    have := S.app₂ (g ≫ a) (𝟙 A) l
    rwa [eb, Category.comp_id] at this
  obtain ⟨F⟩ := hC.tagged (g := g) hb
  have sqM := Fp.isPullback (f ≫ g) g
  obtain ⟨M⟩ := hC.piOver sqM F.q
  let pt := Near.pt f b
  let src := Near.src f b
  have hval : IsOver F.q f F.val := ⟨Fp.snd _ _, F.val_f⟩
  -- the section `b` with its tag, as a map from the near points
  obtain ⟨v, hv, ⟨βv⟩⟩ := M.exists_app src (δ := pt ≫ g)
    (by simp only [src, pt]; rw [← Category.assoc, Near.src_f hb]) F.sec F.sec_fst F.sec_snd
  -- the underlying point of the Pi-type
  have hev : (M.ev ≫ F.val) ≫ f = Fp.snd _ _ := by rw [Category.assoc, F.val_f, M.ev₂]
  obtain ⟨k, hk, ⟨κ⟩⟩ := S.exists_app (M.e ≫ f ≫ g) (δ := M.e ≫ f ≫ g) (Category.comp_id _)
    (M.ev ≫ F.val)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hev)).trans (Fp.w _ _).symm)
    (by rw [Category.comp_id, hev])
  have hvk : (v ≫ k) ≫ S.e = pt ≫ g := by
    rw [Category.assoc, hk, reassoc_of% hv]; simp only [src, pt]
    rw [← Category.assoc, Near.src_f hb]
  have hve : v ≫ M.e ≫ f ≫ g = pt ≫ g := by rw [← hk, ← Category.assoc, hvk]
  have cθ : (Fp.fst (pt ≫ g) g ≫ v ≫ k) ≫ S.e ≫ 𝟙 J = Fp.snd (pt ≫ g) g ≫ g := by
    rw [Category.comp_id, Category.assoc, hvk, Fp.w]
  have cv : (Fp.fst (pt ≫ g) g ≫ v) ≫ M.e ≫ f ≫ g = Fp.snd (pt ≫ g) g ≫ g := by
    rw [Category.assoc, hve, Fp.w]
  let B' : Cell f (M.app (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv ≫ F.val) (Fp.snd _ _ ≫ b) :=
    βv.push hval rfl F.sec_val
  let κ' : Cell f (S.app (Fp.fst (pt ≫ g) g ≫ v ≫ k) (Fp.snd _ _) cθ)
      (M.app (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv ≫ F.val) :=
    κ.res (Fp.lift (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv)
      (by rw [S.comp_app]; exact S.app_congr (by simp) (by simp) _)
      (by rw [← Category.assoc, M.lift_ev])
  let θ : Cell f (S.app (Fp.fst (pt ≫ g) g ≫ v ≫ k) (Fp.snd _ _) cθ) (Fp.snd _ _ ≫ b) := κ' ◇ B'
  obtain ⟨s₀, h₀, h₀', e₀⟩ := Near.exists_section_path (Cell.refl f b)
  have g₀ : ∀ {s : A ⟶ Near f b}, s ≫ pt = 𝟙 A → s ≫ pt ≫ g = 𝟙 A ≫ g := fun h => by
    rw [reassoc_of% h, Category.id_comp]
  have g₁ : ∀ {s : A ⟶ Near f b}, s ≫ pt = 𝟙 A → (Fp.fst g g ≫ s) ≫ pt ≫ g = Fp.snd g g ≫ g :=
    fun h => by rw [Category.assoc, reassoc_of% h, Fp.w]
  have cs : ∀ {s : A ⟶ Near f b}, s ≫ pt = 𝟙 A → (s ≫ v ≫ k) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g := fun h => by
    rw [Category.comp_id, Category.assoc, hvk, g₀ h]
  have cM : ∀ {s : A ⟶ Near f b}, s ≫ pt = 𝟙 A → (s ≫ v) ≫ M.e ≫ f ≫ g = 𝟙 A ≫ g := fun h => by
    rw [Category.assoc, hve, g₀ h]
  -- the cells `θ` at the points `(s z, z)`
  have eS : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), Fp.lift s (𝟙 A) (g₀ h) ≫
      S.app (Fp.fst (pt ≫ g) g ≫ v ≫ k) (Fp.snd _ _) cθ = S.app (s ≫ v ≫ k) (𝟙 A) (cs h) :=
    fun h => by rw [S.comp_app]; exact S.app_congr (by simp) (by simp) _
  have eM : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), Fp.lift s (𝟙 A) (g₀ h) ≫
      M.app (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv = M.app (s ≫ v) (𝟙 A) (cM h) :=
    fun h => by rw [M.comp_app]; exact M.app_congr (by simp) (by simp) _
  have eb' : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), Fp.lift s (𝟙 A) (g₀ h) ≫ Fp.snd _ _ ≫ b =
      b := fun h => by simp
  have eM' : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), Fp.lift s (𝟙 A) (g₀ h) ≫
      M.app (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv ≫ F.val = M.app (s ≫ v) (𝟙 A) (cM h) ≫ F.val :=
    fun h => by rw [← Category.assoc, eM h]
  -- the point of the Pi-type over `s₀` is homotopic to `a`
  have cW : (s₀ ≫ v ≫ k) ≫ S.e ≫ 𝟙 J = g := by rw [cs h₀, Category.id_comp]
  have cW' : (s₀ ≫ v ≫ k) ≫ S.e = (g ≫ a) ≫ S.e := by
    rw [← Category.comp_id S.e, cW, l, Category.id_comp]
  obtain ⟨W⟩ := S.exists_cell cW cW' (θ.res (Fp.lift (Fp.fst g g ≫ s₀) (Fp.snd g g) (g₁ h₀))
    (by rw [S.comp_app]; exact S.app_congr (by simp) (by simp) _)
    (by
      have := congrArg (Fp.snd g g ≫ ·) eb
      simp only [S.comp_app] at this
      rw [Fp.lift_snd_assoc, ← this]
      exact S.app_congr (by rw [Fp.w_assoc]) (Category.comp_id _) _))
  refine ⟨(θ.res _ (eS h₀) (eb' h₀)).symm ◇ S.appCell sq W (𝟙 A) (cs h₀) l, fun h => ?_⟩
  obtain ⟨s₁, h₁, h₁', e₁⟩ := Near.exists_section_path h
  -- the two tagged sections are homotopic
  have hu : s₀ ≫ Near.src f b = s₁ ≫ Near.src f b := h₀'.trans h₁'.symm
  obtain ⟨r⟩ := (F.rigid h₀ h₁ hu (g₁ h₀) (g₁ h₁)).cell
  have eMx : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A) (c'), Fp.lift (Fp.fst g g ≫ s) (Fp.snd g g)
      (g₁ h) ≫ M.app (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv =
        M.app (Fp.fst g g ≫ s ≫ v) (Fp.snd g g) c' :=
    fun h _ => by rw [M.comp_app]; exact M.app_congr (by simp) (by simp) _
  obtain ⟨ζ⟩ := M.exists_cell (a := s₀ ≫ v) (a' := s₁ ≫ v) (δ := g)
    (by rw [cM h₀, Category.id_comp])
    (by rw [Category.assoc, Category.assoc, hv]; exact hu)
    (βv.res _ (eMx h₀ _) rfl ◇ r ◇ (βv.res _ (eMx h₁ _) rfl).symm)
  obtain ⟨σ⟩ := (ho_of_acyclic (p := pt) (x := s₀) (x' := s₁) (h₀.trans h₁.symm)).cell
  have ok : IsOver M.e S.e k := ⟨_, hk⟩
  have ovk : IsOver pt S.e (v ≫ k) := ⟨_, hvk⟩
  let P := S.appCell sq (ζ.push ok (Category.assoc _ _ _) (Category.assoc _ _ _)) (𝟙 A) (cs h₀)
    (cs h₁)
  let Q := S.appCell sq (σ.push ovk rfl rfl) (𝟙 A) (cs h₀) (cs h₁)
  let Z : Cell f (M.app (s₀ ≫ v) (𝟙 A) (cM h₀) ≫ F.val) (M.app (s₁ ≫ v) (𝟙 A) (cM h₁) ≫ F.val) :=
    (M.appCell sqM ζ (𝟙 A) (cM h₀) (cM h₁)).push hval rfl rfl
  have n₁ : P ◇ κ'.res _ (eS h₁) (eM' h₁) = κ'.res _ (eS h₀) (eM' h₀) ◇ Z := by
    have hx : IsOver (Fp.base M.e (f ≫ g) g) f (M.ev ≫ F.val) := by
      obtain ⟨w, hw⟩ := M.isOver_ev sqM
      exact ⟨w ≫ Fp.snd _ _, by rw [Category.assoc, F.val_f, reassoc_of% hw]⟩
    have e : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), Fp.lift s (𝟙 A) (g₀ h) ≫
        Fp.lift (Fp.fst (pt ≫ g) g ≫ v) (Fp.snd _ _) cv = Fp.lift (s ≫ v) (𝟙 A) (cM h) :=
      fun h => Fp.ext (by simp) (by simp)
    have := S.natural sq (τ := M.e) (δ := f ≫ g) (f ≫ g) (Category.comp_id _) hk ok hx _ κ ζ
      (Category.assoc _ _ _) (Category.assoc _ _ _) (cM h₀) (cM h₁) (cs h₀) (cs h₁)
      (y := M.app (s₀ ≫ v) (𝟙 A) (cM h₀) ≫ F.val) (y' := M.app (s₁ ≫ v) (𝟙 A) (cM h₁) ≫ F.val)
      (by rw [← Category.assoc, M.lift_ev]) (by rw [← Category.assoc, M.lift_ev])
      (by rw [S.comp_app]; exact S.app_congr (by simp) (by simp) _)
      (by rw [S.comp_app]; exact S.app_congr (by simp) (by simp) _)
    simp only [κ', Cell.res_res]
    rw [Cell.res_congr (e h₁), Cell.res_congr (e h₀)]
    refine this.trans (congrArg _ ?_)
    exact (Cell.push_push (M.isOver_ev sqM) hval _ _ _ _ _ hx).symm
  have n₂ : Q ◇ θ.res _ (eS h₁) (eb' h₁) = θ.res _ (eS h₀) (eb' h₀) := by
    have hx : IsOver (Fp.base pt g g) f (Fp.snd _ _ ≫ b) := ⟨Fp.snd _ _, by simp [hb]⟩
    have := S.natural sq (τ := pt) (δ := g) g (Category.comp_id _) hvk ovk hx _ θ σ
      rfl rfl (g₀ h₀) (g₀ h₁) (cs h₀) (cs h₁) (eb' h₀) (eb' h₁) (eS h₀) (eS h₁)
    rw [Cell.push_const hx (k₀ := Fp.snd _ _ ≫ b) (by simp), Cell.trans_refl] at this
    exact this
  have n₃ : (B'.res _ (eM' h₀) (eb' h₀)).symm ◇ Z ◇ B'.res _ (eM' h₁) (eb' h₁) = h := by
    have u₀ : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A) (_ : s ≫ Near.src f b = b),
        (Fp.lift s (𝟙 A) (g₀ h) ≫ F.sec) ≫ F.q ≫ Fp.fst _ _ = b := fun h h' => by
      rw [Category.assoc, F.sec_fst, Fp.lift_fst_assoc, h']
    have u₁ : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A),
        (Fp.lift s (𝟙 A) (g₀ h) ≫ F.sec) ≫ F.val = b := fun h => by
      rw [Category.assoc, F.sec_val, eb' h]
    have u₂ : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A),
        (Fp.lift s (𝟙 A) (g₀ h) ≫ F.sec) ≫ F.q ≫ Fp.snd _ _ = b ≫ f := fun h => by
      rw [Category.assoc, F.sec_snd, Fp.lift_snd, hb]
    let β : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), Cell F.q (M.app (s ≫ v) (𝟙 A) (cM h))
      (Fp.lift s (𝟙 A) (g₀ h) ≫ F.sec) := fun h => βv.res _ (eM h) rfl
    have hβ : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A),
        (β h).push hval rfl (u₁ h) = B'.res _ (eM' h) (eb' h) := fun h => by
      rw [Cell.res_push _ _ _ (eM h) rfl]
    have := F.tag_natural ((β h₀).symm ◇ M.appCell sqM ζ (𝟙 A) (cM h₀) (cM h₁) ◇ β h₁)
      hval (u₀ h₀ h₀') (u₀ h₁ h₁') (u₁ h₀) (u₁ h₁) (u₂ h₀) (u₂ h₁)
    rw [F.tag_sec h₀ h₀' _ _ _ _ (by rw [reassoc_of% h₀]), F.tag_sec h₁ h₁' _ _ _ _
      (by rw [reassoc_of% h₁]), e₀, e₁, Cell.refl_trans, Cell.push_trans _ _ _ _ rfl,
      Cell.push_trans _ _ _ _ rfl, Cell.push_symm, hβ h₀, hβ h₁] at this
    exact this
  have t : ∀ {s : A ⟶ Near f b} (h : s ≫ pt = 𝟙 A), θ.res _ (eS h) (eb' h) =
      κ'.res _ (eS h) (eM' h) ◇ B'.res _ (eM' h) (eb' h) := fun h => Cell.res_trans _ _ _ _ _ _
  refine ⟨W.symm ◇ (ζ.push ok (Category.assoc _ _ _) (Category.assoc _ _ _) ◇
    (σ.push ovk rfl rfl).symm) ◇ W, ?_⟩
  rw [S.appCell_trans sq _ _ _ _ (cs h₀), S.appCell_trans sq _ _ _ _ (cs h₀),
    S.appCell_trans sq _ _ _ _ (cs h₁), S.appCell_symm, S.appCell_symm]
  change _ ◇ (P ◇ Q.symm) ◇ _ = _
  have p₁ : P = κ'.res _ (eS h₀) (eM' h₀) ◇ Z ◇ (κ'.res _ (eS h₁) (eM' h₁)).symm := by
    rw [← Cell.trans_assoc, ← n₁, Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]
  have p₂ : Q = θ.res _ (eS h₀) (eb' h₀) ◇ (θ.res _ (eS h₁) (eb' h₁)).symm := by
    rw [← n₂, Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]
  rw [p₁, p₂, ← n₃, t h₀, t h₁]
  simp only [Cell.trans_assoc, Cell.symm_trans_rev, Cell.symm_symm, Cell.trans_symm_cancel,
    Cell.symm_trans_cancel]

end ComputationalPaths.PathCategories
