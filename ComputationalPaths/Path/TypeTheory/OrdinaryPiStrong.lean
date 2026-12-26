/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PiLoopAt
import ComputationalPaths.Path.TypeTheory.PiConstantLoop

/-!
# Ordinary homotopy Pi-types are strong

* `IsPi.isStrongPi`: if a path category has an ordinary homotopy Pi-type for every two composable
  fibrations, then each of its ordinary homotopy Pi-types is strong, in the sense of den Besten,
  arXiv:2010.14313, Definition 4.5.
* `hasPi_iff_strong`: so all ordinary homotopy Pi-types exist exactly if all strong ones do.

So if the values of two dependent functions are connected by a family of paths, then this family
comes from a path between the functions, although extensionality is only assumed in the weak form,
and all computation rules hold only up to homotopy.  One function space between two objects is not
enough (`WeakExponential.lean`), and neither are the function spaces between all pairs of objects
(`AllExponentials.lean`).

Van den Berg and Moerdijk (arXiv:1603.02456, Propositions 5.5 and 5.7) and den Besten (Proposition
5.4) give related statements.  When Pi-types compute strictly, this is a theorem of Voevodsky,
written up by Lumsdaine.  The proof is that of `DependentPath/ValueRuleEnough.lean`, for a path
category.

It is enough to find a loop of a section `a` with a given value `h` (`PiOver.exists_loop`).

1. For each point `z` there is a loop `R z` of `a` whose value at `z` is `h z` (`PiLoopAt.lean`).
2. In a type of functions into the Pi-type, the constant function at `a` has a loop whose value at
   `z` is `R z` (`PiConstantLoop.lean`).
3. The *diagonal* sends such a function `s` to the dependent function `z ↦ s z z`.  It sends the
   loop of step 2 to a loop of `a` whose value at `z` is the value of `R z` at `z`, which is `h z`.

The second half of the file moves this to an arbitrary test object, by base change
(`IsPi.pullback`).
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

section Sections

variable {J A B : C} {g : A ⟶ J} [IsFib g] {f : B ⟶ A} [IsFib f]

/-- The second and the third step: loops with given values at one point give a loop with a given
value at every point. -/
theorem PiOver.exists_loop_of_conj (hC : HasSliceExponentials C) (S : PiOver (𝟙 J) g g (𝟙 A) f)
    (sq : IsPullback g (𝟙 A) (𝟙 J) g) (a : J ⟶ S.E) (ha : a ≫ S.e = 𝟙 J)
    (l : (g ≫ a) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g)
    (hS : ∃ d : Cell f (S.app (g ≫ a) (𝟙 A) l) (S.app (g ≫ a) (𝟙 A) l),
      ∀ h : Cell f (S.app (g ≫ a) (𝟙 A) l) (S.app (g ≫ a) (𝟙 A) l),
        ∃ R : Cell S.e (g ≫ a) (g ≫ a), S.appCell sq R (𝟙 A) l l = d.symm ◇ h ◇ d)
    (h : Cell f (S.app (g ≫ a) (𝟙 A) l) (S.app (g ≫ a) (𝟙 A) l)) :
    ∃ k : Cell S.e a a, S.appCell sq (k.res g rfl rfl) (𝟙 A) l l = h := by
  obtain ⟨d, hd⟩ := hS
  obtain ⟨R, hR⟩ := hd (d ◇ h ◇ d.symm)
  have hR : S.appCell sq R (𝟙 A) l l = h := by
    rw [hR]
    simp only [Cell.trans_assoc, Cell.symm_trans_cancel, Cell.symm_trans, Cell.trans_refl]
  obtain ⟨F⟩ := hC.constantLoop ha R
  have cF : F.val ≫ S.e ≫ 𝟙 J = Fp.snd (F.q ≫ 𝟙 J) g ≫ g := by
    rw [reassoc_of% F.val_e, Fp.w]
  obtain ⟨D, hD, ⟨δ⟩⟩ := S.exists_app F.q (δ := F.q ≫ 𝟙 J) rfl (S.app F.val (Fp.snd _ _) cF)
    (by rw [S.app₁, F.val_e]) (S.app₂ _ _ _)
  have cc : (Fp.fst (S.e ≫ 𝟙 J) g ≫ F.const) ≫ F.q ≫ 𝟙 J = Fp.snd (S.e ≫ 𝟙 J) g ≫ g := by
    rw [Category.assoc, reassoc_of% F.const_q, Fp.w]
  have cD : (Fp.fst (S.e ≫ 𝟙 J) g ≫ F.const ≫ D) ≫ S.e ≫ 𝟙 J = Fp.snd (S.e ≫ 𝟙 J) g ≫ g := by
    simp only [Category.assoc]; rw [reassoc_of% hD, reassoc_of% F.const_q, Fp.w]
  let κ : Fp (S.e ≫ 𝟙 J) g ⟶ Fp (F.q ≫ 𝟙 J) g := Fp.lift (Fp.fst _ _ ≫ F.const) (Fp.snd _ _) cc
  have cκ : (κ ≫ F.val) ≫ S.e ≫ 𝟙 J = Fp.snd (S.e ≫ 𝟙 J) g ≫ g := by
    rw [Category.assoc, cF, ← Category.assoc, Fp.lift_snd]
  -- the function `y ↦ (const g') (R y) y` is homotopic to `g'`
  let Ψ : Cell f (S.app (Fp.fst (S.e ≫ 𝟙 J) g ≫ F.const ≫ D) (Fp.snd _ _) cD)
      (S.app (Fp.fst (S.e ≫ 𝟙 J) g) (Fp.snd _ _) (Fp.w _ _)) :=
    δ.res κ (by rw [S.comp_app]; exact S.app_congr (by simp [κ]) (by simp [κ]) _)
      (by rw [S.comp_app]; exact S.app_congr rfl (Fp.lift_snd _ _ _) _) ◇
      S.appCell sq (F.beta cc) (Fp.snd _ _) cκ (Fp.w _ _)
  obtain ⟨U⟩ := S.exists_cell (a := F.const ≫ D) (a' := 𝟙 S.E) (δ := S.e ≫ 𝟙 J)
    (by rw [Category.assoc, reassoc_of% hD, reassoc_of% F.const_q])
    (by rw [Category.assoc, hD, F.const_q, Category.id_comp])
    (Ψ.res (𝟙 _) (Category.id_comp _)
      ((Category.id_comp _).trans (S.app_congr (Category.comp_id _).symm rfl _)))
  let Υ : Cell f (S.app (Fp.fst (S.e ≫ 𝟙 J) g) (Fp.snd _ _) (Fp.w _ _))
      (S.app (Fp.fst (S.e ≫ 𝟙 J) g) (Fp.snd _ _) (Fp.w _ _)) :=
    (S.appCell sq (U.res (Fp.fst _ _) rfl (Category.comp_id _)) (Fp.snd _ _) cD (Fp.w _ _)).symm ◇ Ψ
  let y₀ : A ⟶ Fp (S.e ≫ 𝟙 J) g := Fp.lift (g ≫ a) (𝟙 A) l
  have ey : y₀ ≫ S.app (Fp.fst (S.e ≫ 𝟙 J) g) (Fp.snd _ _) (Fp.w _ _) = S.app (g ≫ a) (𝟙 A) l := by
    rw [S.comp_app]; exact S.app_congr (Fp.lift_fst _ _ _) (Fp.lift_snd _ _ _) _
  -- it commutes with `h`
  have comm : h ◇ Υ.res y₀ ey ey = Υ.res y₀ ey ey ◇ h := by
    have hk₀ : IsOver (Fp.base S.e (𝟙 J) g) f
        (S.app (Fp.fst (S.e ≫ 𝟙 J) g) (Fp.snd _ _) (Fp.w _ _)) :=
      by
      have := S.app₂ (Fp.fst (S.e ≫ 𝟙 J) g) (Fp.snd _ _) (Fp.w _ _)
      exact ⟨Fp.snd _ _, by simpa using this⟩
    have p₀ : y₀ ≫ Fp.fst _ _ = g ≫ a := Fp.lift_fst _ _ _
    have e : (R.pair (𝟙 J) g p₀ p₀ rfl).push hk₀ ey ey = h := by
      rw [S.push_app sq (Fp.w _ _) (u := Fp.fst _ _) (Fp.base_fst _ _ _).symm
        (Fp.base_snd _ _ _).symm (Fp.w _ _) Cell.isOver_fst hk₀ _ p₀ p₀ l l ey ey
        (Fp.lift_snd _ _ _), Cell.push_pair, hR]
    have := Cell.naturality hk₀ hk₀ Υ (R.pair (𝟙 J) g p₀ p₀ rfl) ey ey ey ey
    rwa [e] at this
  -- the loop
  have hDO : IsOver F.q S.e D := ⟨𝟙 _, by rw [hD, Category.comp_id]⟩
  have hx : IsOver (Fp.base F.q (𝟙 J) g) f (S.app F.val (Fp.snd _ _) cF) :=
    ⟨Fp.snd _ _, by have := S.app₂ F.val (Fp.snd _ _) cF; simpa using this⟩
  have hval : IsOver (Fp.base F.q (𝟙 J) g) S.e F.val :=
    ⟨Fp.fst _ _, by rw [F.val_e, Fp.base_fst]⟩
  let Ua : Cell S.e (a ≫ F.const ≫ D) a := U.res a rfl (Category.comp_id _)
  let L : Cell S.e (a ≫ F.const ≫ D) (a ≫ F.const ≫ D) :=
    F.loop.push hDO (Category.assoc _ _ _) (Category.assoc _ _ _)
  refine ⟨Ua.symm ◇ L ◇ Ua, ?_⟩
  have cg : (g ≫ a ≫ F.const ≫ D) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g := by
    simp only [Category.assoc] at l ⊢
    rw [reassoc_of% hD, reassoc_of% F.const_q, l]
  have cq : (g ≫ a ≫ F.const) ≫ F.q ≫ 𝟙 J = 𝟙 A ≫ g := by
    simp only [Category.assoc] at l ⊢
    rw [reassoc_of% F.const_q, l]
  let y₁ : A ⟶ Fp (F.q ≫ 𝟙 J) g := Fp.lift (g ≫ a ≫ F.const) (𝟙 A) cq
  have yκ : y₀ ≫ κ = y₁ := Fp.ext (by simp [y₀, y₁, κ]) (by simp [y₀, y₁, κ])
  have cv : (y₁ ≫ F.val) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g := by
    rw [Category.assoc, cF, ← Category.assoc, Fp.lift_snd]
  have d₁ : y₁ ≫ S.app (Fp.fst _ _ ≫ D) (Fp.snd _ _)
      (by rw [Category.assoc, reassoc_of% hD, Fp.w]) = S.app (g ≫ a ≫ F.const ≫ D) (𝟙 A) cg := by
    rw [S.comp_app]; exact S.app_congr (by simp [y₁]) (by simp [y₁]) _
  have d₂ : y₁ ≫ S.app F.val (Fp.snd _ _) cF = S.app (y₁ ≫ F.val) (𝟙 A) cv := by
    rw [S.comp_app]; exact S.app_congr rfl (Fp.lift_snd _ _ _) _
  let Δ : Cell f (S.app (g ≫ a ≫ F.const ≫ D) (𝟙 A) cg) (S.app (y₁ ≫ F.val) (𝟙 A) cv) :=
    δ.res y₁ d₁ d₂
  let b : Cell S.e (y₁ ≫ F.val) (g ≫ a) := (F.beta cc).res y₀
    (by rw [← yκ, Category.assoc]) (Fp.lift_fst _ _ _)
  let Bb := S.appCell sq b (𝟙 A) cv l
  let Ug := S.appCell sq (Ua.res g rfl rfl) (𝟙 A) cg l
  have hΥ : Υ.res y₀ ey ey = Ug.symm ◇ Δ ◇ Bb := by
    have m : y₀ ≫ S.app (Fp.fst (S.e ≫ 𝟙 J) g ≫ F.const ≫ D) (Fp.snd _ _) cD =
        S.app (g ≫ a ≫ F.const ≫ D) (𝟙 A) cg := by
      rw [S.comp_app]; exact S.app_congr (by simp [y₀]) (by simp [y₀]) _
    have m' : y₀ ≫ S.app (κ ≫ F.val) (Fp.snd _ _) cκ = S.app (y₁ ≫ F.val) (𝟙 A) cv := by
      rw [S.comp_app]
      exact S.app_congr (by rw [← Category.assoc, yκ]) (Fp.lift_snd _ _ _) _
    have p₀ : y₀ ≫ Fp.fst _ _ = g ≫ a := Fp.lift_fst _ _ _
    simp only [Υ, Ψ]
    rw [Cell.res_trans _ _ _ _ m, Cell.res_trans _ _ _ _ m', Cell.res_symm,
      S.res_appCell sq y₀ _ _ _ _ (b := g ≫ a ≫ F.const ≫ D) (b' := g ≫ a)
        (by rw [← Category.assoc, p₀, Category.assoc]) p₀ (Fp.lift_snd _ _ _),
      S.res_appCell sq y₀ _ _ _ _ (b := y₁ ≫ F.val) (b' := g ≫ a)
        (by rw [← Category.assoc, yκ]) p₀ (Fp.lift_snd _ _ _), Cell.res_res, Cell.res_res,
      Cell.res_congr yκ, Cell.res_congr p₀]
    simp only [Ug, Ua, Δ, Bb, b]
    rw [Cell.res_res]
  have hL : S.appCell sq (L.res g rfl rfl) (𝟙 A) cg cg = Δ ◇ (Bb ◇ h ◇ Bb.symm) ◇ Δ.symm := by
    have q₁ : y₁ ≫ Fp.fst _ _ = g ≫ a ≫ F.const := Fp.lift_fst _ _ _
    have q₂ : y₁ ≫ Fp.snd _ _ = 𝟙 A := Fp.lift_snd _ _ _
    have n := S.natural sq (τ := F.q) (δ := 𝟙 J) (𝟙 J) (Category.comp_id _)
      (by rw [hD, Category.comp_id]) hDO hx _ δ (F.loop.res g rfl rfl)
      (b := g ≫ a ≫ F.const ≫ D) (b' := g ≫ a ≫ F.const ≫ D) (by simp only [Category.assoc])
      (by simp only [Category.assoc]) cq cq cg cg d₂ d₂ d₁ d₁
    rw [S.push_app sq cF (u := Fp.fst _ _) (by rw [F.val_e, Fp.base_fst])
      (Fp.base_snd _ _ _).symm (Fp.w _ _) hval hx _ rfl rfl cv cv d₂ d₂ q₂] at n
    have v := F.val_loop hval q₁ q₂ rfl cc l (by rw [← yκ, Category.assoc]) (Fp.lift_fst _ _ _)
    rw [v, S.appCell_trans sq _ _ _ _ l, S.appCell_trans sq _ _ _ _ l, S.appCell_symm, hR] at n
    simp only [L]
    rw [Cell.res_push _ _ _ rfl rfl]
    change _ ◇ Δ = Δ ◇ (Bb ◇ h ◇ Bb.symm) at n
    rw [← Cell.trans_assoc, ← n, Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]
  rw [Cell.res_trans _ _ _ _ rfl, Cell.res_trans _ _ _ _ rfl, Cell.res_symm,
    S.appCell_trans sq _ _ _ _ cg, S.appCell_trans sq _ _ _ _ cg, S.appCell_symm, hL]
  change Ug.symm ◇ (Δ ◇ (Bb ◇ h ◇ Bb.symm) ◇ Δ.symm) ◇ Ug = h
  have : Ug.symm ◇ (Δ ◇ (Bb ◇ h ◇ Bb.symm) ◇ Δ.symm) ◇ Ug =
      Υ.res y₀ ey ey ◇ h ◇ (Υ.res y₀ ey ey).symm := by
    rw [hΥ]; simp only [Cell.trans_assoc, Cell.symm_trans_rev, Cell.symm_symm]
  rw [this, ← Cell.trans_assoc, ← comm, Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]

/-- **Every loop of values of a section of an ordinary homotopy Pi-type is the value of a loop**, if
all ordinary homotopy Pi-types exist. -/
theorem PiOver.exists_loop (hC : HasPi C) (S : PiOver (𝟙 J) g g (𝟙 A) f)
    (sq : IsPullback g (𝟙 A) (𝟙 J) g) (a : J ⟶ S.E) (ha : a ≫ S.e = 𝟙 J)
    (l : (g ≫ a) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g)
    (h : Cell f (S.app (g ≫ a) (𝟙 A) l) (S.app (g ≫ a) (𝟙 A) l)) :
    ∃ k : Cell S.e a a, S.appCell sq (k.res g rfl rfl) (𝟙 A) l l = h :=
  S.exists_loop_of_conj hC.hasSliceExponentials sq a ha l (S.exists_conj_loop hC sq a l rfl) h

end Sections

section Pullback

variable {W Y Z Y' Z' : C} {p : Y ⟶ Z} [IsFib p] {i : Y' ⟶ Z'} [IsFib i] {a : Y' ⟶ Y} {π : Z' ⟶ Z}

theorem Cell.pull_trans (sq : IsPullback a i p π) {y y' y'' : W ⟶ Y'} (hi : y ≫ i = y' ≫ i)
    (hi' : y' ≫ i = y'' ≫ i) {z z' z'' : W ⟶ Y} (h : y ≫ a = z) (h' : y' ≫ a = z')
    (h'' : y'' ≫ a = z'') (c : Cell p z z') (d : Cell p z' z'') :
    Cell.pull sq (hi.trans hi') h h'' (c ◇ d) =
      Cell.pull sq hi h h' c ◇ Cell.pull sq hi' h' h'' d :=
  (Cell.eq_pull sq _ h h'' (by
    rw [Cell.push_trans _ _ _ _ h', Cell.push_pull, Cell.push_pull])).symm

theorem Cell.pull_symm (sq : IsPullback a i p π) {y y' : W ⟶ Y'} (hi : y ≫ i = y' ≫ i)
    {z z' : W ⟶ Y} (h : y ≫ a = z) (h' : y' ≫ a = z') (c : Cell p z z') :
    Cell.pull sq hi.symm h' h c.symm = (Cell.pull sq hi h h' c).symm :=
  (Cell.eq_pull sq _ h' h (by rw [Cell.push_symm, Cell.push_pull])).symm

end Pullback

section General

variable {E J I X T : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]

theorem valueCell_trans (ε : Fp e g ⟶ X) (hε : ε ≫ f = Fp.snd e g) {d : T ⟶ J}
    {a a' a'' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d) (h'' : a'' ≫ e = d) (c : Cell e a a')
    (c' : Cell e a' a'') : valueCell ε hε h h'' (c ◇ c') =
      valueCell ε hε h h' c ◇ valueCell ε hε h' h'' c' := by
  refine Eq.trans ?_ (Cell.push_trans (isOver_evaluation hε)
    (Cell.pull (Fp.isPullback e g) (by simp) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
      (c.res (Fp.fst d g) rfl rfl))
    (Cell.pull (Fp.isPullback e g) (by simp) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
      (c'.res (Fp.fst d g) rfl rfl)) rfl rfl rfl)
  rw [← Cell.pull_trans, ← Cell.res_trans]
  rfl

variable (e g) in
/-- The point of `E` and the point of `I` in a point of the base change. -/
noncomputable def basePoint (d : T ⟶ J) : Fp (Fp.fst d e ≫ 𝟙 T) (Fp.fst d g) ⟶ Fp e g :=
  Fp.lift (Fp.fst _ _ ≫ Fp.snd d e) (Fp.snd _ _ ≫ Fp.snd d g)
    (by rw [Category.assoc, ← Fp.w, Category.assoc, ← Fp.w, ← Category.assoc, ← Category.assoc,
      ← Fp.w, Category.comp_id])

@[reassoc (attr := simp)] theorem basePoint_fst (d : T ⟶ J) :
    basePoint e g d ≫ Fp.fst e g = Fp.fst _ _ ≫ Fp.snd d e := Fp.lift_fst _ _ _

@[reassoc (attr := simp)] theorem basePoint_snd (d : T ⟶ J) :
    basePoint e g d ≫ Fp.snd e g = Fp.snd _ _ ≫ Fp.snd d g := Fp.lift_snd _ _ _

/-- The evaluation of the base change. -/
noncomputable def baseEvaluation {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g) (d : T ⟶ J) :
    Fp (Fp.fst d e ≫ 𝟙 T) (Fp.fst d g) ⟶ Fp (Fp.snd d g) f :=
  Fp.lift (Fp.snd _ _) (basePoint e g d ≫ ε) (by rw [Category.assoc, hε, basePoint_snd])

@[reassoc (attr := simp)] theorem baseEvaluation_fst {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g)
    (d : T ⟶ J) : baseEvaluation hε d ≫ Fp.fst _ _ = Fp.snd _ _ := Fp.lift_fst _ _ _

@[reassoc (attr := simp)] theorem baseEvaluation_snd {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g)
    (d : T ⟶ J) : baseEvaluation hε d ≫ Fp.snd _ _ = basePoint e g d ≫ ε := Fp.lift_snd _ _ _

/-- The value of a point of the base change, as a value of the corresponding point. -/
theorem comp_baseEvaluation {U : C} {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g) (d : T ⟶ J)
    {y : U ⟶ Fp (Fp.fst d e ≫ 𝟙 T) (Fp.fst d g)} {y' : U ⟶ Fp e g}
    (h : y ≫ Fp.fst _ _ ≫ Fp.snd d e = y' ≫ Fp.fst e g)
    (h' : y ≫ Fp.snd _ _ ≫ Fp.snd d g = y' ≫ Fp.snd e g) :
    (y ≫ baseEvaluation hε d) ≫ Fp.snd _ _ = y' ≫ ε := by
  rw [Category.assoc, baseEvaluation_snd, ← Category.assoc]
  congr 1
  exact Fp.ext (by simp [h]) (by simp [h'])

/-- The value of a cell of the base change, as a value of the corresponding cell. -/
theorem push_baseEvaluation {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g) {d : T ⟶ J}
    {b b' : T ⟶ Fp d e} {a a' : T ⟶ E} (hb : b ≫ Fp.snd d e = a) (hb' : b' ≫ Fp.snd d e = a')
    (h : a ≫ e = d) (h' : a' ≫ e = d) (k : Cell (Fp.fst d e) b b')
    {y y' : Fp d g ⟶ Fp (Fp.fst d e ≫ 𝟙 T) (Fp.fst d g)} (hy : y ≫ Fp.fst _ _ = Fp.fst d g ≫ b)
    (hy' : y' ≫ Fp.fst _ _ = Fp.fst d g ≫ b') (hi : y ≫ Fp.snd _ _ = 𝟙 _)
    (hi' : y' ≫ Fp.snd _ _ = 𝟙 _)
    (o : IsOver (Fp.base (Fp.fst d e) (𝟙 T) (Fp.fst d g)) (Fp.fst (Fp.snd d g) f)
      (baseEvaluation hε d)) {x x' : Fp d g ⟶ Fp (Fp.snd d g) f}
    (hx : y ≫ baseEvaluation hε d = x) (hx' : y' ≫ baseEvaluation hε d = x')
    (hv : x ≫ Fp.snd _ _ = valueAt ε d a h) (hv' : x' ≫ Fp.snd _ _ = valueAt ε d a' h') :
    (((k.res (Fp.fst d g) rfl rfl).pair (𝟙 T) (Fp.fst d g) hy hy' (hi.trans hi'.symm)).push o hx
      hx').push (Cell.isOver_of_isPullback (Fp.isPullback (Fp.snd d g) f).flip) hv hv' =
      valueCell ε hε h h'
        (k.push (Cell.isOver_of_isPullback (Fp.isPullback d e).flip) hb hb') := by
  -- both sides are the action of `basePoint ≫ ε`
  have o₁ : IsOver (Fp.base (Fp.fst d e) (𝟙 T) (Fp.fst d g)) (Fp.snd e g) (basePoint e g d) :=
    ⟨Fp.snd _ _ ≫ Fp.snd _ _, by simp⟩
  have o₂ : IsOver (Fp.base (Fp.fst d e) (𝟙 T) (Fp.fst d g)) f (basePoint e g d ≫ ε) :=
    ⟨Fp.snd _ _ ≫ Fp.snd _ _, by rw [Category.assoc, hε]; simp⟩
  have o₂' : IsOver (Fp.base (Fp.fst d e) (𝟙 T) (Fp.fst d g)) f
      (baseEvaluation hε d ≫ Fp.snd _ _) := by rw [baseEvaluation_snd]; exact o₂
  have w : y ≫ basePoint e g d =
      Fp.lift (Fp.fst d g ≫ a) (Fp.snd d g) (by rw [Category.assoc, h, Fp.w]) :=
    Fp.ext (by simp [← hb, reassoc_of% hy]) (by simp [reassoc_of% hi])
  have w' : y' ≫ basePoint e g d =
      Fp.lift (Fp.fst d g ≫ a') (Fp.snd d g) (by rw [Category.assoc, h', Fp.w]) :=
    Fp.ext (by simp [← hb', reassoc_of% hy']) (by simp [reassoc_of% hi'])
  have o₃ : IsOver (Fp.base (Fp.fst d e) (𝟙 T) (Fp.fst d g)) e
      (Fp.fst _ _ ≫ Fp.snd d e) := ⟨Fp.fst _ _ ≫ d, by simp [← Fp.w]⟩
  have o₃' : IsOver (Fp.base (Fp.fst d e) (𝟙 T) (Fp.fst d g)) e
      (basePoint e g d ≫ Fp.fst _ _) := by rw [basePoint_fst]; exact o₃
  rw [Cell.push_push _ _ _ _ _ _ _ o₂', Cell.push_congr (baseEvaluation_snd hε d)]
  refine (Cell.push_push o₁ (isOver_evaluation hε) _ w w' rfl rfl o₂).symm.trans ?_
  unfold valueCell
  congr 1
  refine Cell.eq_pull _ _ _ _ ?_
  rw [Cell.push_push _ _ _ _ _ _ _ o₃', Cell.push_congr (basePoint_fst d)]
  refine (Cell.push_push Cell.isOver_fst (Cell.isOver_of_isPullback (Fp.isPullback d e).flip) _
    hy hy' (by rw [Category.assoc, hb]) (by rw [Category.assoc, hb']) o₃).symm.trans ?_
  rw [Cell.push_pair]
  exact (Cell.res_push _ _ _ rfl rfl).symm

/-- The base change of an ordinary homotopy Pi-type along `d : T ⟶ J`. -/
noncomputable def IsPi.pullback {ε : Fp e g ⟶ X} (hε : IsPi e g f ε) (d : T ⟶ J) :
    PiOver (𝟙 T) (Fp.fst d g) (Fp.fst d g) (𝟙 _) (Fp.fst (Fp.snd d g) f) where
  E := Fp d e
  e := Fp.fst d e
  fib := inferInstance
  ev := baseEvaluation hε.over d
  ev₁ := by rw [baseEvaluation_fst_assoc, ← Fp.w, Category.comp_id]
  ev₂ := by rw [baseEvaluation_fst_assoc]; exact Category.comp_id _
  exists_lam {U} d' δ hδ x h₁ h₂ := by
    obtain rfl : d' = δ := by simpa using hδ
    have h₃ : x ≫ Fp.fst _ _ = Fp.snd _ _ := by simpa using h₂
    let φ : Fp (d' ≫ d) g ⟶ Fp d' (Fp.fst d g) := Fp.lift (Fp.fst _ _)
      (Fp.lift (Fp.fst _ _ ≫ d') (Fp.snd _ _) (by rw [Category.assoc, Fp.w])) (by simp)
    let ψ : Fp d' (Fp.fst d g) ⟶ Fp (d' ≫ d) g := Fp.lift (Fp.fst _ _) (Fp.snd _ _ ≫ Fp.snd _ _)
      (by rw [← Category.assoc, Fp.w, Category.assoc, Fp.w, Category.assoc])
    have ψφ : ψ ≫ φ = 𝟙 _ := Fp.ext (by simp [φ, ψ])
      (Fp.ext (by simp [φ, ψ, Fp.w]) (by simp [φ, ψ]))
    obtain ⟨b, hb, k⟩ := hε.exists_lam (d' ≫ d) (φ ≫ x ≫ Fp.snd _ _)
      (by simp only [Category.assoc]; rw [← Fp.w, reassoc_of% h₃]; simp [φ])
    obtain ⟨c⟩ := (k.pre ψ).cell
    refine ⟨Fp.lift d' b hb.symm, Fp.lift_fst _ _ _, ?_⟩
    refine (Cell.pull (Fp.isPullback (Fp.snd d g) f).flip ?_ (z := ψ ≫ valueAt ε _ b hb)
      (z' := ψ ≫ φ ≫ x ≫ Fp.snd _ _) ?_ (by rw [reassoc_of% ψφ]) c).ho
    · simp [h₃]
    · exact (comp_baseEvaluation hε.over d (by simp [ψ]) (by simp [ψ])).trans
        (Category.assoc ψ _ ε)
  ext {U} a a' δ h h' l k := by
    obtain rfl : a ≫ Fp.fst d e = δ := by simpa using h
    have e₁ : (a ≫ Fp.snd d e) ≫ e = (a ≫ Fp.fst d e) ≫ d := by simp [Fp.w]
    have e₂ : (a' ≫ Fp.snd d e) ≫ e = (a ≫ Fp.fst d e) ≫ d := by rw [l]; simp [Fp.w]
    obtain ⟨c⟩ := k.cell
    let φ : Fp ((a ≫ Fp.fst d e) ≫ d) g ⟶ Fp (a ≫ Fp.fst d e) (Fp.fst d g) :=
      Fp.lift (Fp.fst _ _)
        (Fp.lift (Fp.fst _ _ ≫ a ≫ Fp.fst d e) (Fp.snd _ _) ((Category.assoc _ _ _).trans
          (Fp.w ((a ≫ Fp.fst d e) ≫ d) g)))
        (by simp)
    obtain ⟨c'⟩ := (hε.ext ((a ≫ Fp.fst d e) ≫ d) (a ≫ Fp.snd d e) (a' ≫ Fp.snd d e) e₁ e₂
      (((c.push (Cell.isOver_of_isPullback (Fp.isPullback (Fp.snd d g) f).flip) rfl rfl).res φ
        (by
          rw [← Category.assoc, ← Category.assoc]
          exact comp_baseEvaluation _ _ (by simp [φ]) (by simp [φ]))
        (by
          rw [← Category.assoc, ← Category.assoc]
          exact comp_baseEvaluation _ _ (by simp [φ]) (by simp [φ]))).ho)).cell
    exact (Cell.pull (Fp.isPullback d e).flip l rfl rfl c').ho

/-- An ordinary homotopy Pi-type is strong if the sections of its base changes have loops with all
values. -/
theorem IsPi.isStrongPi_of_loops {ε : Fp e g ⟶ X} (hε : IsPi e g f ε)
    (loops : ∀ {T : C} (d : T ⟶ J) (sq : IsPullback (Fp.fst d g) (𝟙 _) (𝟙 T) (Fp.fst d g))
      (b : T ⟶ (hε.pullback d).E) (_ : b ≫ (hε.pullback d).e = 𝟙 T) (l)
      (h : Cell (Fp.fst (Fp.snd d g) f) ((hε.pullback d).app (Fp.fst d g ≫ b) (𝟙 _) l)
        ((hε.pullback d).app (Fp.fst d g ≫ b) (𝟙 _) l)),
      ∃ k : Cell (hε.pullback d).e b b,
        (hε.pullback d).appCell sq (k.res (Fp.fst d g) rfl rfl) (𝟙 _) l l = h) :
    IsStrongPi e g f ε := by
  refine ⟨hε.toIsWeakPi, fun {T} d a a' h h' c => ?_⟩
  obtain ⟨k₀⟩ := (hε.ext d a a' h h' c.ho).cell
  suffices ∃ k : Cell e a a, valueCell ε hε.over h h k =
      c ◇ (valueCell ε hε.over h h' k₀).symm by
    obtain ⟨k, hk⟩ := this
    exact ⟨k ◇ k₀, by rw [valueCell_trans ε hε.over h h h' k k₀, hk, Cell.trans_assoc,
      Cell.symm_trans, Cell.trans_refl]⟩
  generalize c ◇ (valueCell ε hε.over h h' k₀).symm = c₁
  -- the section of the base change that `a` gives
  let S := hε.pullback d
  let b : T ⟶ Fp d e := Fp.lift (𝟙 T) a (by rw [h, Category.id_comp])
  have sq : IsPullback (Fp.fst d g) (𝟙 _) (𝟙 T) (Fp.fst d g) := IsPullback.of_vert_isIso ⟨by simp⟩
  have hb : b ≫ Fp.snd d e = a := Fp.lift_snd _ _ _
  have l : (Fp.fst d g ≫ b) ≫ Fp.fst d e ≫ 𝟙 T = 𝟙 _ ≫ Fp.fst d g := by simp [b]
  have v : S.app (Fp.fst d g ≫ b) (𝟙 _) l ≫ Fp.snd (Fp.snd d g) f = valueAt ε d a h := by
    refine comp_baseEvaluation hε.over d ?_ ?_
    · exact ((Fp.lift_fst_assoc _ _ l _).trans ((Category.assoc _ _ _).trans
        (by rw [hb]))).trans (Fp.lift_fst _ _ _).symm
    · exact ((Fp.lift_snd_assoc _ _ l _).trans (Category.id_comp _)).trans (Fp.lift_snd _ _ _).symm
  obtain ⟨k, hk⟩ := loops d sq b (Fp.lift_fst _ _ _) l
    (Cell.pull (Fp.isPullback (Fp.snd d g) f).flip rfl v v c₁)
  refine ⟨k.push (Cell.isOver_of_isPullback (Fp.isPullback d e).flip) hb hb, ?_⟩
  have := congrArg (fun c => c.push (Cell.isOver_of_isPullback
    (Fp.isPullback (Fp.snd d g) f).flip) v v) hk
  simp only [Cell.push_pull] at this
  rw [← this]
  exact (push_baseEvaluation hε.over hb hb h h k (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    (Fp.lift_snd _ _ _) (Fp.lift_snd _ _ _) _ _ _ _ _).symm

/-- **If a path category has all ordinary homotopy Pi-types, they are all strong.** -/
theorem IsPi.isStrongPi (hC : HasPi C) {ε : Fp e g ⟶ X} (hε : IsPi e g f ε) :
    IsStrongPi e g f ε :=
  hε.isStrongPi_of_loops fun d sq b hb l h => (hε.pullback d).exists_loop hC sq b hb l h

/-- **All ordinary homotopy Pi-types exist exactly if all strong ones do.** -/
theorem hasPi_iff_strong : HasPi C ↔ ∀ {X I J : C} (f : X ⟶ I) (g : I ⟶ J) [IsFib f] [IsFib g],
    ∃ (E : C) (e : E ⟶ J) (_ : IsFib e) (ε : Fp e g ⟶ X), IsStrongPi e g f ε :=
  ⟨fun hC _ _ _ f g _ _ => by
    obtain ⟨E, e, he, ε, h⟩ := hC f g; exact ⟨E, e, he, ε, h.isStrongPi hC⟩,
  fun h _ _ _ f g _ _ => by obtain ⟨E, e, he, ε, h⟩ := h f g; exact ⟨E, e, he, ε, h.isPi⟩⟩

end General

end ComputationalPaths.PathCategories
