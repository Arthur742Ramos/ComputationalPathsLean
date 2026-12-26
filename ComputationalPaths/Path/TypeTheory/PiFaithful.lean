/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.SliceExponentials
import ComputationalPaths.Path.TypeTheory.StrongChoices

/-!
# Homotopies between functions are equal if their values are

* `IsPi.valueCell_injective`: if a path category has all ordinary homotopy Pi-types, two
  homotopies between points of an ordinary homotopy Pi-type are equal, up to homotopy over the end
  points, if their values are.
* `IsPi.valueCell_bijective`: with `IsPi.isStrongPi`, every homotopy between values is the value
  of exactly one homotopy.
* `IsExponential.actCell_bijective`: the same for the ordinary homotopy exponential of two
  objects. So evaluation is an equivalence from the groupoid of maps `T ⟶ E` to that of maps `T ⊗
  X ⟶ Y`.

The proof uses the Pi-type `H` of the homotopies between values, over the pairs of points of `E`.
The value of a path gives a map `Φ` from the paths of `E` to `H`. Points of `H` are equal values,
and so give paths of `E`, since `E` is ordinary: this is a map `Ψ` back. The composite `Φ ≫ Ψ`
changes a path only by a loop that depends on its start, because this can be checked at the
trivial paths. And `Φ` sends paths with equal values to homotopic points, because `H` is ordinary.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

variable {E J I X : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]

/-- **Homotopies with equal values are equal**, if all ordinary homotopy Pi-types exist. -/
theorem IsPi.valueCell_injective (hC : HasPi C) {ε : Fp e g ⟶ X} (hε : IsPi e g f ε) {T : C}
    {d : T ⟶ J} {a a' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d) :
    Function.Injective (valueCell ε hε.over h h') := by
  intro k k' hk
  -- the homotopies between the values of two points
  let δ : Fp e e ⟶ J := Fp.fst e e ≫ e
  have δ₂ : Fp.snd e e ≫ e = δ := (Fp.w e e).symm
  have o : ∀ {T : C} {d : T ⟶ J} {a : T ⟶ E} (h : a ≫ e = d), valueAt ε d a h ≫ f = Fp.snd d g :=
    fun h => by rw [valueAt, Category.assoc, hε.over, Fp.lift_snd]
  let θ : Fp δ g ⟶ Fp f f := Fp.lift (valueAt ε δ (Fp.fst e e) rfl) (valueAt ε δ (Fp.snd e e) δ₂)
    ((o _).trans (o _).symm)
  have θ₁ : ∀ {T : C} {d : T ⟶ J} (w : T ⟶ Fp e e) (hw : w ≫ δ = d) {a : T ⟶ E}
      (_ : w ≫ Fp.fst e e = a) (h : a ≫ e = d),
      Fp.lift (Fp.fst d g ≫ w) (Fp.snd d g) (by rw [Category.assoc, hw, Fp.w]) ≫ θ ≫ Fp.fst f f =
        valueAt ε d a h := by
    intro T d w hw a ha h
    subst ha
    rw [Fp.lift_fst]
    exact comp_valueAt ε w hw _ _
  have θ₂ : ∀ {T : C} {d : T ⟶ J} (w : T ⟶ Fp e e) (hw : w ≫ δ = d) {a : T ⟶ E}
      (_ : w ≫ Fp.snd e e = a) (h : a ≫ e = d),
      Fp.lift (Fp.fst d g ≫ w) (Fp.snd d g) (by rw [Category.assoc, hw, Fp.w]) ≫ θ ≫ Fp.snd f f =
        valueAt ε d a h := by
    intro T d w hw a ha h
    subst ha
    rw [Fp.lift_snd]
    exact comp_valueAt ε w hw _ _
  obtain ⟨H⟩ := hC.piOver (Fp.isPullback δ g) (Fp.fst θ (Pa.m f))
  -- a point of `H` gives a path of `E`
  have hev : H.ev ≫ Fp.fst θ (Pa.m f) = Fp.lift (Fp.fst (H.e ≫ δ) g ≫ H.e) (Fp.snd _ _)
      (by rw [Category.assoc, Fp.w]) :=
    Fp.ext (by rw [Category.assoc, H.ev₁, Fp.lift_fst]) (by rw [Category.assoc, H.ev₂, Fp.lift_snd])
  have ev₁ : (H.ev ≫ Fp.snd θ (Pa.m f)) ≫ Pa.s f =
      valueAt ε (H.e ≫ δ) (H.e ≫ Fp.fst e e) (by rw [Category.assoc]) := by
    rw [Category.assoc, ← Pa.m_fst, ← Category.assoc (Fp.snd _ _), ← Fp.w, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ ≫ Fp.fst f f) hev).trans (θ₁ H.e rfl rfl _))
  have ev₂ : (H.ev ≫ Fp.snd θ (Pa.m f)) ≫ Pa.t f =
      valueAt ε (H.e ≫ δ) (H.e ≫ Fp.snd e e) (by rw [Category.assoc, δ₂]) := by
    rw [Category.assoc, ← Pa.m_snd, ← Category.assoc (Fp.snd _ _), ← Fp.w, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ ≫ Fp.snd f f) hev).trans (θ₂ H.e rfl rfl _))
  obtain ⟨Ψ, Ψ₁, Ψ₂⟩ := hε.ext (H.e ≫ δ) _ _ _ _ ⟨_, ev₁, ev₂⟩
  have hΨ : Ψ ≫ Pa.m e = H.e := Fp.ext (by simpa using Ψ₁) (by simpa using Ψ₂)
  -- a path of `E` gives a point of `H`
  let d₀ : Pa e ⟶ J := Pa.s e ≫ e
  obtain ⟨K₀, K₁, K₂, hK⟩ := (valueCell ε hε.over (d := d₀) rfl (Pa.s_p e).symm
    (Cell.gen e)).mk_surjective
  let B : Fp d₀ g ⟶ Fp δ g := Fp.lift (Fp.fst d₀ g ≫ Pa.m e) (Fp.snd d₀ g)
    (by rw [← Fp.w]; simp [δ, d₀])
  have hB : B ≫ θ = K₀ ≫ Pa.m f := Fp.ext
    (by rw [Category.assoc, Category.assoc, Pa.m_fst, K₁]
        exact θ₁ (Pa.m e) (by simp [δ, d₀]) (Pa.m_fst e) _)
    (by rw [Category.assoc, Category.assoc, Pa.m_snd, K₂]
        exact θ₂ (Pa.m e) (by simp [δ, d₀]) (Pa.m_snd e) _)
  obtain ⟨Φ, Φ₁, Φ₂⟩ := H.exists_lam (Pa.m e) (δ := d₀) (by simp [δ, d₀]) (Fp.lift B K₀ hB)
    (by rw [Fp.lift_fst_assoc]; exact Fp.lift_fst _ _ _)
    (by rw [Fp.lift_fst_assoc]; exact Fp.lift_snd _ _ _)
  -- paths with equal values give homotopic points
  subst h
  obtain ⟨K, rfl, rfl, rfl⟩ := k.mk_surjective
  obtain ⟨K', l, l', rfl⟩ := k'.mk_surjective
  let τ : ∀ L : T ⟶ Pa e, L ≫ Pa.s e = K ≫ Pa.s e → (Fp ((K ≫ Pa.s e) ≫ e) g ⟶ Fp d₀ g) :=
    fun L hL => Fp.lift (Fp.fst _ g ≫ L) (Fp.snd _ g)
      (by rw [← Fp.w, ← hL]; simp [d₀])
  have hτ : ∀ L (hL : L ≫ Pa.s e = K ≫ Pa.s e) (hL' : L ≫ Pa.t e = K ≫ Pa.t e),
      ∃ m m', valueCell ε hε.over rfl h' (Cell.mk L hL hL') = Cell.mk (τ L hL ≫ K₀) m m' := by
    intro L hL hL'
    have hd : L ≫ d₀ = (K ≫ Pa.s e) ≫ e := by rw [← hL, Category.assoc]
    have := res_valueCell hε.over L hd
      rfl (Pa.s_p e).symm (Cell.gen e) hL hL' rfl h'
      (by rw [comp_valueAt ε L hd]; simp only [hL]) (by rw [comp_valueAt ε L hd]; simp only [hL'])
    rw [Cell.mk_eq_res, ← this, hK]
    exact ⟨_, _, Cell.res_mk _ _ _ _ _ _⟩
  have hm : ∀ L (hL : L ≫ Pa.s e = K ≫ Pa.s e) (hL' : L ≫ Pa.t e = K ≫ Pa.t e),
      L ≫ Pa.m e = K ≫ Pa.m e := fun L hL hL' => Fp.ext (by simpa using hL) (by simpa using hL')
  have main : Ho H.e (K ≫ Φ) (K' ≫ Φ) := by
    have w : ∀ L (_ : L ≫ Pa.s e = K ≫ Pa.s e), (L ≫ Φ) ≫ H.e ≫ δ = (K ≫ Pa.s e) ≫ e := by
      intro L hL
      rw [Category.assoc, reassoc_of% Φ₁, ← hL]; simp [δ]
    refine H.ext _ _ (w K rfl) (w K' l) (by simp only [Category.assoc, Φ₁, hm K' l l']) ?_
    have key : ∀ L (hL : L ≫ Pa.s e = K ≫ Pa.s e), Ho (Fp.fst θ (Pa.m f))
        (Fp.lift (Fp.fst _ g ≫ L ≫ Φ) (Fp.snd ((K ≫ Pa.s e) ≫ e) g)
          (by rw [Category.assoc (Fp.fst _ _), w L hL, Fp.w]) ≫ H.ev)
        (τ L hL ≫ Fp.lift B K₀ hB) := by
      intro L hL
      have := Φ₂.pre (τ L hL)
      rw [← Category.assoc] at this
      convert this using 2
      exact Fp.ext (by simp [τ]) (by simp [τ])
    obtain ⟨m, m', q⟩ := hτ K rfl rfl
    obtain ⟨n, n', q'⟩ := hτ K' l l'
    rw [q, q', Cell.mk_eq] at hk
    obtain ⟨c⟩ := hk.cell
    refine (key K rfl).trans (Ho.trans ?_ (key K' l).symm)
    refine (Cell.pull (Fp.isPullback θ (Pa.m f)).flip ?_ (by simp) (by simp) c).ho
    simp only [Category.assoc, Fp.lift_fst]
    exact Fp.ext (by simp [B, τ, hm K' l l']) (by simp [B, τ])
  -- the composite changes a path by a loop at its start
  have s₁ : (Φ ≫ Ψ) ≫ Pa.s e = Pa.s e := by
    rw [Category.assoc, Ψ₁, reassoc_of% Φ₁, Pa.m_fst]
  have s₂ : (Φ ≫ Ψ) ≫ Pa.t e = Pa.t e := by
    rw [Category.assoc, Ψ₂, reassoc_of% Φ₁, Pa.m_snd]
  let c₀ : Cell e (Pa.s e) (Pa.t e) := Cell.mk (Φ ≫ Ψ) s₁ s₂
  let u : Cell e (𝟙 E) (𝟙 E) := c₀.res (Pa.r e) (Pa.r_s e) (Pa.r_t e)
  have hu : (u.res (Pa.s e) (Category.comp_id _) (Category.comp_id _)).symm ◇ c₀ = Cell.gen e := by
    refine Cell.ext_weq' (Pa.r e) (Pa.r_s e) (Pa.r_t e) ?_
    rw [Cell.res_trans _ _ _ _ (Pa.r_s e) _, Cell.res_symm _ _ (Pa.r_s e) (Pa.r_s e), Cell.res_res,
      Cell.gen_r', Cell.res_congr (Pa.r_s e), Cell.res_id]
    exact Cell.symm_trans _
  have c₀K : c₀.res K rfl rfl = c₀.res K' l l' := by
    rw [Cell.res_mk, Cell.res_mk, Cell.mk_eq]
    have := main.post (p' := Pa.m e) Ψ (𝟙 _) (by rw [hΨ, Category.comp_id])
    simpa only [Category.assoc] using this
  have : ∀ L (hL : L ≫ Pa.s e = K ≫ Pa.s e) (hL' : L ≫ Pa.t e = K ≫ Pa.t e), Cell.mk L hL hL' =
      (u.res (K ≫ Pa.s e) (Category.comp_id _) (Category.comp_id _)).symm ◇ c₀.res L hL hL' := by
    intro L hL hL'
    rw [Cell.mk_eq_res, ← hu, Cell.res_trans _ _ _ _ hL _, Cell.res_symm _ _ hL hL, Cell.res_res,
      Cell.res_congr hL]
  rw [this K rfl rfl, this K' l l', c₀K]

/-- **Every homotopy between values is the value of exactly one homotopy**, if all ordinary homotopy
Pi-types exist. -/
theorem IsPi.valueCell_bijective (hC : HasPi C) {ε : Fp e g ⟶ X} (hε : IsPi e g f ε) {T : C}
    {d : T ⟶ J} {a a' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d) :
    Function.Bijective (valueCell ε hε.over h h') :=
  ⟨hε.valueCell_injective hC h h', fun c => (hε.isStrongPi hC).full d a a' h h' c⟩

/-- **Homotopies between maps into an exponential are the homotopies between their values.**  If all
ordinary homotopy Pi-types exist and `ε : E ⊗ X ⟶ Y` is an ordinary homotopy exponential, then
taking values is a bijection from the homotopies between `a` and `a'` to those between `(a ▷ X) ≫ ε` and
`(a' ▷ X) ≫ ε`, up to homotopy over the end points. -/
theorem IsExponential.actCell_bijective (hC : HasPi C) {E X Y : C} {ε : E ⊗ X ⟶ Y}
    (hε : IsExponential ε) {T : C} (a a' : T ⟶ E) {y y' : T ⊗ X ⟶ Y} (h : (a ▷ X) ≫ ε = y)
    (h' : (a' ▷ X) ≫ ε = y') :
    Function.Bijective fun k : Cell (toUnit E) a a' => actCell ε (k.res (fst T X) rfl rfl) (snd T X)
      (y := y) (y' := y') (by rw [← h]; congr 1; ext <;> simp)
      (by rw [← h']; congr 1; ext <;> simp) := by
  let β : Fp (toUnit T) (toUnit X) ⟶ T ⊗ X := lift (Fp.fst _ _) (Fp.snd _ _)
  have hβ : toFp (toUnit T) X ≫ β = 𝟙 _ := by ext <;> simp [β, toFp]
  have hβ' : β ≫ toFp (toUnit T) X = 𝟙 _ := Fp.ext (by simp [β, toFp]) (by simp [β, toFp])
  have m : ∀ {a : T ⟶ E} {y : T ⊗ X ⟶ Y} (_ : (a ▷ X) ≫ ε = y),
      valueAt (familyEvaluation ε) (toUnit T) a (toUnit_unique _ _) ≫ snd X Y = β ≫ y :=
    fun h => by rw [← h]; exact (valueAt_snd ε _ _ _).symm
  have l : ∀ y : T ⊗ X ⟶ Y, toFp (toUnit T) X ≫ β ≫ y = y := fun y => by rw [reassoc_of% hβ]
  have val := fun k : Cell (toUnit E) a a' => res_push_valueCell ε hε.isPi.over
    (toUnit_unique (a ≫ toUnit E) (toUnit T)) (toUnit_unique _ _) k (m h) (m h') (l y) (l y')
    (by rw [← h]; congr 1; ext <;> simp) (by rw [← h']; congr 1; ext <;> simp)
  have inj : Function.Injective fun c : Cell (toUnit Y) (β ≫ y) (β ≫ y') =>
      c.res (toFp (toUnit T) X) (l y) (l y') := fun c c' e => by
    have := congrArg (fun c => c.res β (y := β ≫ y) (y' := β ≫ y') rfl rfl) e
    simpa only [Cell.res_res, Cell.res_congr hβ', Cell.res_id] using this
  constructor
  · intro k k' e
    simp only [← val] at e
    exact hε.isPi.valueCell_injective hC _ _ (Cell.push_injective (isPullback_snd X Y) _ _ (inj e))
  · intro c
    obtain ⟨k, hk⟩ := (hε.isPi.isStrongPi hC).full (toUnit T) a a' (toUnit_unique _ _)
      (toUnit_unique _ _) (Cell.pull (isPullback_snd X Y) (by rw [valueAt_fst, valueAt_fst])
        (m h) (m h') (c.res β rfl rfl))
    refine ⟨k, ?_⟩
    simp only [← val, hk, Cell.push_pull, Cell.res_res, Cell.res_congr hβ, Cell.res_id]

end ComputationalPaths.PathCategories
