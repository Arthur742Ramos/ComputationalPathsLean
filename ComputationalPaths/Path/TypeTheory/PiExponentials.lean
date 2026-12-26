/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.OrdinaryPiStrong
import ComputationalPaths.Path.TypeTheory.AllExponentials

/-!
# Homotopy exponentials in a path category with all Pi-types

* `IsExponential.isStrongExponential`: in a path category with all ordinary homotopy Pi-types, every
  ordinary homotopy exponential is strong (den Besten, arXiv:2010.14313, Definition 4.4).
* `not_hasPi_torsionGroupoid`: so the path category of the small torsion groupoids, where every two
  objects have an ordinary homotopy exponential, does not have all ordinary homotopy Pi-types.

A homotopy exponential of `X` and `Y` is a homotopy Pi-type of the constant family `X ⊗ Y` over `X`,
along the map from `X` to the terminal object (`IsExponential.isPi`).  The file also compares the
homotopies of `PathCategory.lean`, which use any path object, with those for the chosen path objects
(`homotopic_iff_ho`, `Ho.fibHomotopic`).
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## The two forms of homotopies -/

/-- The chosen path object of `Y`. -/
noncomputable def chosenPath (Y : C) : PathObject Y where
  obj := Pa (toUnit Y)
  r := Pa.r _
  s := Pa.s _
  t := Pa.t _
  r_s := Pa.r_s _
  r_t := Pa.r_t _
  weq := IsWeq.out
  fib := by
    let i : Fp (toUnit Y) (toUnit Y) ⟶ Y ⊗ Y := lift (Fp.fst _ _) (Fp.snd _ _)
    have : IsIso i := ⟨Fp.lift (fst Y Y) (snd Y Y) (toUnit_unique _ _),
      Fp.ext (by simp [i]) (by simp [i]), by ext <;> simp [i]⟩
    have h : lift (Pa.s (toUnit Y)) (Pa.t (toUnit Y)) = Pa.m _ ≫ i := by ext <;> simp [i]
    rw [h]
    exact IsFib.out

/-- Homotopic maps are homotopic over the terminal object. -/
theorem homotopic_iff_ho {X Y : C} {f g : X ⟶ Y} : Homotopic f g ↔ Ho (toUnit Y) f g := by
  constructor
  · rintro ⟨P, H, rfl, rfl⟩
    have : IsWeq P.r := ⟨P.weq⟩
    exact (exists_path_of_weq P.r (toUnit_unique _ _) (by
      rw [P.r_s, P.r_t]; exact Ho.rfl _)).pre H
  · rintro ⟨H, h, h'⟩; exact ⟨chosenPath Y, H, h, h'⟩

/-- Maps that are homotopic over `I` for the chosen path objects are so in the sense of
`FibHomotopic`. -/
theorem Ho.fibHomotopic {X Y I : C} {p : Y ⟶ I} [IsFib p] {f g : X ⟶ Y} (h : Ho p f g) :
    FibHomotopic p f g := by
  obtain ⟨H, h, h'⟩ := h
  refine ⟨⟨Pa p, Pa.r p, Pa.s p, Pa.t p, Pa.r_s p, Pa.r_t p, Pa.s_p p, IsWeq.out,
    fun {Q} a b sq => ?_⟩, H, h, h'⟩
  let i : Fp p p ⟶ Q := sq.lift (Fp.fst _ _) (Fp.snd _ _) (Fp.w _ _)
  have : IsIso i := ⟨Fp.lift a b sq.w, Fp.ext (by simp [i]) (by simp [i]),
    sq.hom_ext (by simp [i]) (by simp [i])⟩
  have e : sq.lift (Pa.s p) (Pa.t p) (Pa.s_p p) = Pa.m p ≫ i :=
    sq.hom_ext (by simp [i]) (by simp [i])
  rw [e]
  exact IsFib.out

/-! ## A homotopy exponential is a Pi-type over the terminal object -/

variable {E X Y : C}

omit [PathCategory C] in
theorem isPullback_snd (X Y : C) : IsPullback (snd X Y) (fst X Y) (toUnit Y) (toUnit X) :=
  ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd s.fst) (by simp) (by simp)
    fun s m h h' => by ext <;> simp [← h, ← h']⟩⟩

/-- The evaluation, as a map to the family `X ⊗ Y` over `X`. -/
noncomputable def familyEvaluation (ε : E ⊗ X ⟶ Y) : Fp (toUnit E) (toUnit X) ⟶ X ⊗ Y :=
  lift (Fp.snd _ _) (lift (Fp.fst _ _) (Fp.snd _ _) ≫ ε)

/-- The projections from `T ⊗ X`, as a map to the pullback. -/
noncomputable def toFp {T : C} (d : T ⟶ 𝟙_ C) (X : C) : T ⊗ X ⟶ Fp d (toUnit X) :=
  Fp.lift (fst T X) (snd T X) (toUnit_unique _ _)

theorem familyEvaluation_snd (ε : E ⊗ X ⟶ Y) :
    familyEvaluation ε ≫ snd X Y = lift (Fp.fst _ _) (Fp.snd _ _) ≫ ε := lift_snd _ _

theorem toFp_valueAt (ε : E ⊗ X ⟶ Y) {T : C} (d : T ⟶ 𝟙_ C) (a : T ⟶ E) (h) :
    toFp d X ≫ valueAt (familyEvaluation ε) d a h ≫ snd X Y = (a ▷ X) ≫ ε := by
  rw [valueAt, Category.assoc, familyEvaluation_snd, ← Category.assoc, ← Category.assoc]
  congr 1
  ext <;> simp [toFp]

theorem valueAt_snd (ε : E ⊗ X ⟶ Y) {T : C} (d : T ⟶ 𝟙_ C) (a : T ⟶ E) (h) :
    lift (Fp.fst d (toUnit X)) (Fp.snd _ _) ≫ (a ▷ X) ≫ ε =
      valueAt (familyEvaluation ε) d a h ≫ snd X Y := by
  rw [valueAt, Category.assoc, familyEvaluation_snd, ← Category.assoc, ← Category.assoc]
  congr 1
  ext <;> simp

theorem valueAt_fst (ε : E ⊗ X ⟶ Y) {T : C} (d : T ⟶ 𝟙_ C) (a : T ⟶ E) (h) :
    valueAt (familyEvaluation ε) d a h ≫ fst X Y = Fp.snd _ _ := by
  simp [valueAt, familyEvaluation]

theorem IsExponential.isPi {ε : E ⊗ X ⟶ Y} (hε : IsExponential ε) :
    IsPi (toUnit E) (toUnit X) (fst X Y) (familyEvaluation ε) where
  over := lift_fst _ _
  exists_lam {T} d x hx := by
    obtain ⟨a, k⟩ := hε.1 T (toFp d X ≫ x ≫ snd X Y)
    obtain ⟨c⟩ := ((homotopic_iff_ho.1 k).pre (lift (Fp.fst d (toUnit X)) (Fp.snd _ _))).cell
    have e : lift (Fp.fst d (toUnit X)) (Fp.snd _ _) ≫ toFp d X = 𝟙 _ :=
      Fp.ext (by simp [toFp]) (by simp [toFp])
    exact ⟨a, toUnit_unique _ _, (Cell.pull (isPullback_snd X Y)
      ((valueAt_fst ε d a _).trans hx.symm) (valueAt_snd ε d a _).symm
      (by rw [reassoc_of% e]) c).ho⟩
  ext {T} d a a' h h' k := by
    refine homotopic_iff_ho.1 (hε.2 T a a' (homotopic_iff_ho.2 ?_))
    have := (k.post (p' := toUnit Y) (snd X Y) (toUnit X) (toUnit_unique _ _)).pre (toFp d X)
    rwa [toFp_valueAt, toFp_valueAt] at this

/-! ## The action of an evaluation on cells -/

theorem Cell.res_pull {W V Y Z Y' Z' : C} {p : Y ⟶ Z} [IsFib p] {i : Y' ⟶ Z'} [IsFib i]
    {a : Y' ⟶ Y} {π : Z' ⟶ Z} (sq : IsPullback a i p π) (σ : V ⟶ W) {y y' : W ⟶ Y'}
    (hi : y ≫ i = y' ≫ i) {z z' : W ⟶ Y} (h : y ≫ a = z) (h' : y' ≫ a = z') (c : Cell p z z')
    {w w' : V ⟶ Y'} (l : σ ≫ y = w) (l' : σ ≫ y' = w') {u u' : V ⟶ Y} (m : σ ≫ z = u)
    (m' : σ ≫ z' = u') : (Cell.pull sq hi h h' c).res σ l l' =
      Cell.pull sq (by rw [← l, ← l', Category.assoc, hi, Category.assoc])
        (by rw [← l, Category.assoc, h, m]) (by rw [← l', Category.assoc, h', m'])
        (c.res σ m m') := by
  refine Cell.eq_pull sq _ _ _ ?_
  rw [← Cell.res_push _ _ _ (h := h) (h' := h') (e := m) (e' := m') l l', Cell.push_pull]

omit [PathCategory C] in
theorem isOver_toUnit {Y Z Y' : C} (p : Y ⟶ Z) (h : Z ⟶ 𝟙_ C) (k : Y ⟶ Y') :
    IsOver p (toUnit Y') k := ⟨h, toUnit_unique _ _⟩

section Act

variable (ε : E ⊗ X ⟶ Y) {W V : C}

/-- The value of a cell of `E` at a point of `X`. -/
noncomputable def actCell {a a' : W ⟶ E} (c : Cell (toUnit E) a a') (i : W ⟶ X) {y y' : W ⟶ Y}
    (h : lift a i ≫ ε = y) (h' : lift a' i ≫ ε = y') : Cell (toUnit Y) y y' :=
  (Cell.pull (Fp.isPullback (toUnit E) (toUnit X)) (y := Fp.lift a i (toUnit_unique _ _))
    (y' := Fp.lift a' i (toUnit_unique _ _)) (by simp) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    c).push (k := lift (Fp.fst _ _) (Fp.snd _ _) ≫ ε) (isOver_toUnit _ (toUnit X) _)
      (by rw [← h, ← Category.assoc]; congr 1; ext <;> simp)
      (by rw [← h', ← Category.assoc]; congr 1; ext <;> simp)

theorem actCell_refl (a : W ⟶ E) (i : W ⟶ X) {y : W ⟶ Y} (h h' : lift a i ≫ ε = y) :
    actCell ε (Cell.refl _ a) i h h' = Cell.refl _ _ := by
  rw [actCell, ← Cell.eq_pull (d := Cell.refl _ _) _ _ _ _ (Cell.push_refl _ _ _ _),
    Cell.push_refl]

theorem res_actCell (σ : V ⟶ W) {a a' : W ⟶ E} (c : Cell (toUnit E) a a') (i : W ⟶ X)
    {y y' : W ⟶ Y} (h : lift a i ≫ ε = y) (h' : lift a' i ≫ ε = y') {z z' : V ⟶ Y}
    (m : σ ≫ y = z) (m' : σ ≫ y' = z')
    {b b' : V ⟶ E} (l : σ ≫ a = b) (l' : σ ≫ a' = b') {i' : V ⟶ X} (hi : σ ≫ i = i') :
    (actCell ε c i h h').res σ m m' = actCell ε (c.res σ l l') i'
      (by rw [← l, ← hi, ← comp_lift, Category.assoc, h, m])
      (by rw [← l', ← hi, ← comp_lift, Category.assoc, h', m']) := by
  subst l l' hi
  have e : ∀ b : W ⟶ E, σ ≫ Fp.lift (a := toUnit E) b i (toUnit_unique _ _) =
      Fp.lift (a := toUnit E) (p := toUnit X) (σ ≫ b) (σ ≫ i) (toUnit_unique _ _) := fun b =>
    Fp.ext (by simp) (by simp)
  rw [actCell, actCell, Cell.res_push _ _ _ (e a) (e a'), Cell.res_pull _ _ _ _ _ _ _ _ rfl rfl]

/-- The value of a homotopy for the Pi-type, in terms of `actCell`. -/
theorem res_push_valueCell (hε : familyEvaluation ε ≫ fst X Y = Fp.snd _ _) {T : C}
    {d : T ⟶ 𝟙_ C} {a a' : T ⟶ E} (h h') (k : Cell (toUnit E) a a')
    {z z' : Fp d (toUnit X) ⟶ Y} (m : valueAt (familyEvaluation ε) d a h ≫ snd X Y = z)
    (m' : valueAt (familyEvaluation ε) d a' h' ≫ snd X Y = z') {y y' : T ⊗ X ⟶ Y}
    (l : toFp d X ≫ z = y) (l' : toFp d X ≫ z' = y') (n n') :
    ((valueCell (familyEvaluation ε) hε h h' k).push
      (Cell.isOver_of_isPullback (isPullback_snd X Y)) m m').res (toFp d X) l l' =
      actCell ε (k.res (fst T X) rfl rfl) (snd T X) n n' := by
  have o : IsOver (Fp.snd (toUnit E) (toUnit X)) (toUnit Y) (familyEvaluation ε ≫ snd X Y) :=
    isOver_toUnit _ (toUnit X) _
  have e : ∀ (b : T ⟶ E) (q : (Fp.fst d (toUnit X) ≫ b) ≫ toUnit E = Fp.snd _ _ ≫ toUnit X),
      toFp d X ≫ Fp.lift (Fp.fst d (toUnit X) ≫ b) (Fp.snd _ _) q =
        Fp.lift (p := toUnit X) (fst T X ≫ b) (snd T X) (toUnit_unique _ _) := fun b _ =>
    Fp.ext (by simp [toFp]) (by simp [toFp])
  refine (congrArg (fun c => Cell.res (toFp d X) c l l') (Cell.push_push (isOver_evaluation hε) _ _
    rfl rfl m m' o)).trans ?_
  rw [Cell.push_congr (familyEvaluation_snd ε),
    Cell.res_push _ _ _ (e a _) (e a' _), Cell.res_pull (u := fst T X ≫ a) (u' := fst T X ≫ a')
      _ _ _ _ _ _ _ _ (by simp [toFp]) (by simp [toFp]), Cell.res_res,
    Cell.res_congr (show toFp d X ≫ Fp.fst d (toUnit X) = fst T X by simp [toFp])]
  rfl

end Act

/-! ## The result -/

instance isWeq_whiskerRight {A B : C} (p : A ⟶ B) [IsFib p] [IsWeq p] (X : C) : IsWeq (p ▷ X) := by
  have sq : IsPullback (p ▷ X) (fst A X) (fst B X) p :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd (s.fst ≫ snd _ _))
      (fun s => by ext <;> simp [s.condition]) (fun s => by simp)
      fun s m h h' => by ext <;> simp [← h, ← h']⟩⟩
  exact ⟨PathCategory.acyclic_pullback sq IsFib.out IsWeq.out⟩

instance isWeq_whiskerLeft {A B : C} (p : A ⟶ B) [IsFib p] [IsWeq p] (X : C) : IsWeq (X ◁ p) := by
  have sq : IsPullback (X ◁ p) (snd X A) (snd X B) p :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst _ _) s.snd)
      (fun s => by ext <;> simp [s.condition]) (fun s => by simp)
      fun s m h h' => by ext <;> simp [← h, ← h']⟩⟩
  exact ⟨PathCategory.acyclic_pullback sq IsFib.out IsWeq.out⟩

/-- An ordinary homotopy exponential is strong if it is a strong homotopy Pi-type. -/
theorem IsExponential.isStrongExponential_of_isStrongPi {ε : E ⊗ X ⟶ Y} (hε : IsExponential ε)
    (hP : IsStrongPi (toUnit E) (toUnit X) (fst X Y) (familyEvaluation ε)) :
    IsStrongExponential ε := by
  have w₁ : IsWeq (Pa.r (toUnit E) ⊗ₘ Pa.r (toUnit X)) := by
    have : IsWeq (Pa.s (toUnit E) ⊗ₘ Pa.s (toUnit X)) := by rw [tensorHom_def]; infer_instance
    exact isWeq_of_section (g := Pa.s (toUnit E) ⊗ₘ Pa.s (toUnit X)) (by simp)
  have w₂ : IsWeq (Pa.r (toUnit E) ▷ X) :=
    isWeq_of_section (g := Pa.s (toUnit E) ▷ X) (by simp [← comp_whiskerRight])
  have r₁ : (Pa.r (toUnit E) ⊗ₘ Pa.r (toUnit X)) ≫ (Pa.s (toUnit E) ⊗ₘ Pa.s (toUnit X)) = 𝟙 _ := by
    simp
  have r₂ : (Pa.r (toUnit E) ⊗ₘ Pa.r (toUnit X)) ≫ (Pa.t (toUnit E) ⊗ₘ Pa.t (toUnit X)) = 𝟙 _ := by
    simp
  obtain ⟨M, hM, hr⟩ := exists_extension (p := Pa.m (toUnit Y))
    (Pa.r (toUnit E) ⊗ₘ Pa.r (toUnit X))
    (Fp.lift ((Pa.s (toUnit E) ⊗ₘ Pa.s (toUnit X)) ≫ ε) ((Pa.t (toUnit E) ⊗ₘ Pa.t (toUnit X)) ≫ ε)
      (toUnit_unique _ _)) (ε ≫ Pa.r (toUnit Y))
    (Fp.ext (by simp only [Category.assoc, Pa.r_m, Fp.lift_fst, reassoc_of% r₁, Category.comp_id])
      (by simp only [Category.assoc, Pa.r_m, Fp.lift_snd, reassoc_of% r₂, Category.comp_id]))
  obtain ⟨hs, ht⟩ := (Pa.comp_m _ _).1 hM
  have fO : IsFib (lift (Pa.s (toUnit Y)) (Pa.t (toUnit Y))) := ⟨(chosenPath Y).fib⟩
  have conv : ∀ {W : C} {U V : W ⟶ Pa (toUnit Y)}, Ho (Pa.m (toUnit Y)) U V →
      FibHomotopic (lift (Pa.s (toUnit Y)) (Pa.t (toUnit Y))) U V := fun h => by
    have := h.post (p' := lift (Pa.s (toUnit Y)) (Pa.t (toUnit Y))) (𝟙 _)
      (lift (Fp.fst _ _) (Fp.snd _ _)) (by ext <;> simp)
    rw [Category.comp_id, Category.comp_id] at this
    exact this.fibHomotopic
  -- `M` on paths of `E` and points of `X`
  have key : actCell ε ((Cell.gen (toUnit E)).res (fst _ X) rfl rfl) (snd _ X) rfl rfl =
      Cell.mk ((Pa (toUnit E) ◁ Pa.r (toUnit X)) ≫ M)
        (by rw [Category.assoc, hs, ← Category.assoc]; congr 1; ext <;> simp)
        (by rw [Category.assoc, ht, ← Category.assoc]; congr 1; ext <;> simp) := by
    refine Cell.ext_weq' (y := ε) (y' := ε) (Pa.r (toUnit E) ▷ X)
      (by rw [← Category.assoc]; convert Category.id_comp ε using 2; ext <;> simp)
      (by rw [← Category.assoc]; convert Category.id_comp ε using 2; ext <;> simp) ?_
    rw [res_actCell ε _ _ _ _ _ _ _ (b := fst E X) (b' := fst E X) (by simp) (by simp)
      (i' := snd E X) (by simp), Cell.res_res, Cell.res_congr (whiskerRight_fst _ _),
      Cell.gen_r, actCell_refl, Cell.res_mk]
    refine (Cell.mk_eq.2 ?_).symm
    convert hr using 1
    rw [← Category.assoc, tensorHom_def]
  refine ⟨hε.1, chosenPath E, chosenPath X, chosenPath Y, ⟨M, hs, ht, conv hr⟩, ?_⟩
  intro T f g H hs' ht'
  let β : Fp (toUnit T) (toUnit X) ⟶ T ⊗ X := lift (Fp.fst _ _) (Fp.snd _ _)
  have hβ : toFp (toUnit T) X ≫ β = 𝟙 _ := by ext <;> simp [β, toFp]
  let c : Cell (toUnit Y) ((f ▷ X) ≫ ε) ((g ▷ X) ≫ ε) := Cell.mk H hs' ht'
  obtain ⟨k, hk⟩ := hP.full (toUnit T) f g (toUnit_unique _ _) (toUnit_unique _ _)
    (Cell.pull (isPullback_snd X Y) (by rw [valueAt_fst, valueAt_fst])
      (valueAt_snd ε _ f _).symm (valueAt_snd ε _ g _).symm (c.res β rfl rfl))
  obtain ⟨K, h, h', rfl⟩ := Cell.mk_surjective k
  have e := congrArg (fun c => (c.push (Cell.isOver_of_isPullback (isPullback_snd X Y))
    (valueAt_snd ε _ f _).symm (valueAt_snd ε _ g _).symm).res (toFp (toUnit T) X)
      (y := (f ▷ X) ≫ ε) (y' := (g ▷ X) ≫ ε)
      (by rw [reassoc_of% hβ]) (by rw [reassoc_of% hβ])) hk
  simp only [Cell.push_pull] at e
  rw [Cell.res_res, Cell.res_congr hβ, Cell.res_id, res_push_valueCell ε _ _ _ _ _ _ _ _
    (by congr 1; ext <;> simp) (by congr 1; ext <;> simp)] at e
  have e₁ : ((K ⊗ₘ Pa.r (toUnit X)) ≫ M) ≫ Pa.s (toUnit Y) = (f ▷ X) ≫ ε := by
    rw [Category.assoc, hs, ← Category.assoc]; congr 1; ext <;> simp [h]
  have e₂ : ((K ⊗ₘ Pa.r (toUnit X)) ≫ M) ≫ Pa.t (toUnit Y) = (g ▷ X) ≫ ε := by
    rw [Category.assoc, ht, ← Category.assoc]; congr 1; ext <;> simp [h']
  refine ⟨K, h, h', conv (Cell.mk_eq.1 (Eq.trans (?_ : Cell.mk _ e₁ e₂ = _) e))⟩
  have e₃ := congrArg (fun c => c.res (K ▷ X) (y := (f ▷ X) ≫ ε) (y' := (g ▷ X) ≫ ε)
    (by rw [← Category.assoc]; congr 1; ext <;> simp [h])
    (by rw [← Category.assoc]; congr 1; ext <;> simp [h'])) key
  simp only [Cell.res_mk] at e₃
  rw [res_actCell ε _ _ _ _ _ _ _ (b := fst T X ≫ f) (b' := fst T X ≫ g) (by simp [h])
    (by simp [h']) (i' := snd T X) (by simp), Cell.res_res,
    Cell.res_congr (whiskerRight_fst _ _)] at e₃
  rw [Cell.mk_eq_res K h h', Cell.res_res, e₃]
  exact Cell.mk_congr (by rw [← Category.assoc, tensorHom_def]) _ _

/-- **In a path category with all ordinary homotopy Pi-types, every ordinary homotopy exponential is
strong.** -/
theorem IsExponential.isStrongExponential (hC : HasPi C) {ε : E ⊗ X ⟶ Y} (hε : IsExponential ε) :
    IsStrongExponential ε := hε.isStrongExponential_of_isStrongPi (hε.isPi.isStrongPi hC)

/-- The path category of the small torsion groupoids has all ordinary homotopy exponentials
(`evaluate_isExponential`), but not all ordinary homotopy Pi-types. -/
theorem not_hasPi_torsionGroupoid : ¬ HasPi TorsionGroupoid := fun h =>
  not_isStrongExponential _ ((evaluate_isExponential numbers loops).isStrongExponential h)

end ComputationalPaths.PathCategories
