/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PiExponentials

/-!
# Pi-types of composite families

Let `E` be a homotopy Pi-type of `f : Y ⟶ I` along `g : I ⟶ J`, and `q : Z ⟶ Y` a fibration. A
section of `Z` is a section `a` of `Y` and a section of `Z` over the values of `a`. So one expects
a Pi-type `E'` of the pullback of `q` along the evaluation of `E`, taken along `E ×_J I ⟶ E`, to
be a Pi-type of `Z` along `g`.

* `IsStrongPi.comp_piOver`: this holds if `E` is strong and `E'` is ordinary.
* `IsPi.comp`: so it holds for ordinary Pi-types, if all of them exist, and
  `IsPi.isStrongPi_comp`: then the result is strong.
* `IsExponential.of_isPi`, `IsExponential.isStrongExponential_of_isPi`: the case of exponentials,
  the construction in van den Berg and Moerdijk, arXiv:1603.02456, Proposition 5.5. They leave the
  verification to the reader. Den Besten, arXiv:2010.14313, Propositions 5.1 and 5.2, verifies it
  for weak and for strong Pi-types, and reports being unable to do so for ordinary ones.

The strong property is used to lift a homotopy between values in `Y` to a homotopy between points
of `E`, along which the points of `E'` are then moved. The rest of a homotopy between values in
`Z` has a trivial image in `Y`, so it comes from a homotopy over `Y` (`Cell.ho_of_push_eq_refl`).
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Cells with a trivial image -/

section Vertical

variable {W X Y Z : C} {q : X ⟶ Y} [IsFib q] {p : Y ⟶ Z} [IsFib p]

/-- The transport `m` of a point along a path only depends on the class of the path. -/
theorem Ho.transport {m : Fp q (Pa.s p) ⟶ X} (hm : m ≫ q = Fp.snd _ _ ≫ Pa.t p) {x : W ⟶ X}
    {H H' : W ⟶ Pa p} (c : Ho (Pa.m p) H H') (h : x ≫ q = H ≫ Pa.s p) (h' : x ≫ q = H' ≫ Pa.s p) :
    Ho q (Fp.lift x H h ≫ m) (Fp.lift x H' h' ≫ m) := by
  let κ : Fp (q ≫ p) p ⟶ Fp p p := Fp.base q p p
  let m' : Fp κ (Pa.m p) ⟶ X := Fp.lift (Fp.fst _ _ ≫ Fp.fst _ _) (Fp.snd _ _)
    (by rw [← Pa.m_fst, ← Category.assoc (Fp.snd _ _), ← Fp.w]; simp [κ]) ≫ m
  have hm' : m' ≫ q = Fp.fst _ _ ≫ Fp.snd _ _ := by
    simp only [m', Category.assoc, hm, Fp.lift_snd_assoc]
    rw [← Pa.m_snd, ← Category.assoc, ← Fp.w]; simp [κ]
  have t : H ≫ Pa.t p = H' ≫ Pa.t p := by
    have := congrArg (· ≫ Fp.snd p p) c.over; simpa using this
  let b : W ⟶ Fp (q ≫ p) p := Fp.lift x (H ≫ Pa.t p)
    (by rw [reassoc_of% h, Pa.s_p, Category.assoc])
  obtain ⟨c⟩ := c.cell
  obtain ⟨d, -⟩ := Cell.exists_pull (Fp.isPullback κ (Pa.m p)).flip
    (y := Fp.lift b H (Fp.ext (by simp [b, κ, h]) (by simp [b, κ])))
    (y' := Fp.lift b H' (Fp.ext (by simp [b, κ, h']) (by simp [b, κ, t])))
    (by simp) (Fp.lift_snd _ _ _) (Fp.lift_snd _ _ _) c
  have := d.ho.post (p' := q) m' (Fp.snd _ _) hm'
  convert this using 1
  all_goals
    simp only [m', ← Category.assoc]; congr 1
    exact Fp.ext (by simp [b]) (by simp)

/-- **A cell over `Z` with a trivial image in `Y` comes from a homotopy over `Y`.** -/
theorem Cell.ho_of_push_eq_refl {x x' : W ⟶ X} (c : Cell (q ≫ p) x x') {y : W ⟶ Y} (h : x ≫ q = y)
    (h' : x' ≫ q = y) (e : c.push (isOver_base q p) h h' = Cell.refl p y) : Ho q x x' := by
  subst h
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  obtain ⟨m, hm, k⟩ := exists_extension (p := q) (based p q) (Fp.snd _ _ ≫ Pa.t p) (𝟙 X) (by simp)
  let ap := Cell.ap (isOver_base q p)
  have hs : ap ≫ Pa.s p = Pa.s (q ≫ p) ≫ q := Cell.ap_s _
  have ht : ap ≫ Pa.t p = Pa.t (q ≫ p) ≫ q := Cell.ap_t _
  -- the end of a path is the transport of the start
  have key : Ho q (Fp.lift (Pa.s (q ≫ p)) ap hs.symm ≫ m) (Pa.t (q ≫ p)) := by
    refine exists_path_of_weq (Pa.r (q ≫ p)) (by rw [Category.assoc, hm]; simp [ht]) ?_
    have := Ho.transport (q := q) hm (x := 𝟙 X) (Cell.r_ap (isOver_base q p))
      (by rw [Category.assoc, hs]; simp) (by simp)
    rw [Pa.r_t]
    refine Ho.trans ?_ k
    convert this using 1
    · rw [← Category.assoc]; congr 1
      exact Fp.ext (by simp) (by simp [ap])
    · rfl
  have k₁ := key.pre H
  rw [Cell.push_mk, Cell.refl, Cell.mk_eq] at e
  have k₂ := Ho.transport (q := q) hm (x := H ≫ Pa.s (q ≫ p)) e
    (by simp) (by simp)
  have k₃ := k.pre (H ≫ Pa.s (q ≫ p))
  rw [Category.comp_id] at k₃
  refine k₃.symm.trans (Ho.trans ?_ (k₂.symm.trans (Ho.trans ?_ k₁)))
  · convert Ho.rfl (p := q) _ using 1
    simp only [← Category.assoc]; congr 1
    exact Fp.ext (by simp) (by simp)
  · convert Ho.rfl (p := q) _ using 1
    simp only [← Category.assoc]; congr 1
    exact Fp.ext (by simp) (by simp [ap])

end Vertical

/-! ## The value of a homotopy between pairs -/

section Composite

variable {E' E J I Y Z : C} {e : E ⟶ J} [IsFib e] {e' : E' ⟶ E} [IsFib e'] {g : I ⟶ J} [IsFib g]
  {f : Y ⟶ I} [IsFib f] {q : Z ⟶ Y} [IsFib q]

/-- The value of a homotopy between pairs lies over the value of its first component. -/
theorem push_valueCell_of_comp {ε : Fp e g ⟶ Y} (hε : ε ≫ f = Fp.snd e g)
    {ν : Fp (e' ≫ e) g ⟶ Z} (hν : ν ≫ q ≫ f = Fp.snd _ _) (hq : ν ≫ q = Fp.base e' e g ≫ ε)
    {T : C} {d : T ⟶ J} {b b' : T ⟶ E'} (h : b ≫ e' ≫ e = d) (h' : b' ≫ e' ≫ e = d)
    {a a' : T ⟶ E} (l : b ≫ e' = a) (l' : b' ≫ e' = a') (m : a ≫ e = d) (m' : a' ≫ e = d)
    (c : Cell (e' ≫ e) b b') (n n') :
    (valueCell ν hν h h' c).push (Cell.isOver_base q f) n n' =
      valueCell ε hε m m' (c.push (Cell.isOver_base e' e) l l') := by
  subst l l'
  have w : ∀ (b : T ⟶ E') (h : b ≫ e' ≫ e = d), Fp.lift (Fp.fst d g ≫ b) (Fp.snd d g)
      (by rw [Category.assoc, h, Fp.w]) ≫ Fp.base e' e g =
        Fp.lift (Fp.fst d g ≫ b ≫ e') (Fp.snd d g)
          (by simp only [Category.assoc, h, Fp.w]) := fun b h =>
    Fp.ext (by simp) (by simp)
  have o : IsOver (Fp.snd (e' ≫ e) g) (Fp.snd e g) (Fp.base e' e g) := ⟨𝟙 _, by simp⟩
  have o₁ : IsOver (Fp.snd (e' ≫ e) g) f (ν ≫ q) := ⟨𝟙 _, by simpa using hν⟩
  have o₂ : IsOver (Fp.snd (e' ≫ e) g) f (Fp.base e' e g ≫ ε) := ⟨𝟙 _, by simp [hε]⟩
  have o₃ : IsOver (Fp.snd (e' ≫ e) g) e (Fp.base e' e g ≫ Fp.fst e g) := ⟨g, by simp [← Fp.w]⟩
  have o₄ : IsOver (Fp.snd (e' ≫ e) g) e (Fp.fst (e' ≫ e) g ≫ e') := ⟨g, by simp [← Fp.w]⟩
  refine (Cell.push_push _ _ _ _ _ _ _ o₁).trans ((Cell.push_congr hq _ _ _ _).trans ?_)
  refine (Cell.push_push o (isOver_evaluation hε) _ (w b h) (w b' h') rfl rfl o₂).symm.trans ?_
  rw [valueCell]
  congr 1
  refine Cell.eq_pull (Fp.isPullback e g) _ _ _ ?_
  rw [Cell.push_push _ _ _ _ _ _ _ o₃, Cell.push_congr (Fp.base_fst _ _ _)]
  refine (Cell.push_push (Cell.isOver_of_isPullback (Fp.isPullback (e' ≫ e) g))
    (Cell.isOver_base e' e) _ (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    (Category.assoc _ _ _) (Category.assoc _ _ _) o₄).symm.trans ?_
  rw [Cell.push_pull]
  exact (Cell.res_push _ _ _ _ _).symm

/-! ## Pi-types of composites -/

/-- **The Pi-type of a composite**, for a strong Pi-type `E` and an ordinary Pi-type `S` over it,
whose points are applied to points of `I`. -/
theorem IsStrongPi.comp_piOver {ε : Fp e g ⟶ Y} (hε : IsStrongPi e g f ε)
    (S : PiOver e g (Fp.fst e g) (Fp.snd e g) (Fp.fst ε q)) :
    IsPi (S.e ≫ e) g (q ≫ f) (S.ev ≫ Fp.snd ε q) := by
  let ν : Fp (S.e ≫ e) g ⟶ Z := S.ev ≫ Fp.snd ε q
  have hν₁ : S.ev ≫ Fp.fst ε q = Fp.base S.e e g :=
    Fp.ext (by rw [Category.assoc, S.ev₁, Fp.base_fst]) (by rw [Category.assoc, S.ev₂, Fp.base_snd])
  have hq : ν ≫ q = Fp.base S.e e g ≫ ε := by
    simp only [ν]; rw [Category.assoc, ← Fp.w, ← Category.assoc, hν₁]
  have hν : ν ≫ q ≫ f = Fp.snd _ _ := by
    rw [← Category.assoc, hq, Category.assoc, hε.over, Fp.base_snd]
  -- the first component of a value
  have hval : ∀ {T : C} {d : T ⟶ J} {b : T ⟶ S.E} {a : T ⟶ E}
      (h : b ≫ S.e ≫ e = d) (l : b ≫ S.e = a)
      (m : a ≫ e = d), valueAt ν d b h ≫ q = valueAt ε d a m := by
    intro T d b a h l m
    subst l
    rw [valueAt, Category.assoc, hq, valueAt, ← Category.assoc]
    congr 1
    exact Fp.ext (by simp) (by simp)
  refine ⟨⟨hν, fun {T} d z hz => ?_⟩, fun {T} d b b' h h' c => ?_⟩
  · -- the first component, then the second one over the values of the first
    obtain ⟨a, h, c⟩ := hε.exists_lam d (z ≫ q) (by rw [Category.assoc, hz])
    obtain ⟨c⟩ := c.symm.cell
    obtain ⟨z', hz', D, -⟩ := Cell.exists_lift_path q z rfl c
    let x : Fp d g ⟶ Fp ε q := Fp.lift (Fp.lift (Fp.fst d g ≫ a) (Fp.snd d g)
      (by rw [Category.assoc, h, Fp.w])) z' hz'.symm
    have hx₁ : x ≫ Fp.fst ε q = _ := Fp.lift_fst _ _ _
    have hx₂ : x ≫ Fp.snd ε q = z' := Fp.lift_snd _ _ _
    obtain ⟨b, hb, k⟩ := S.exists_lam a h x
      (by rw [reassoc_of% hx₁, Fp.lift_fst])
      (by rw [reassoc_of% hx₁, Fp.lift_snd])
    have hb' : b ≫ S.e = a := hb
    refine ⟨b, by rw [← Category.assoc, hb', h], ?_⟩
    have := k.post (p' := q) (Fp.snd ε q) ε (Fp.w ε q).symm
    rw [Category.assoc] at this
    obtain ⟨k⟩ := this.cell
    have k := (k.weaken f).ho
    rw [hx₂] at k
    exact k.trans D.ho.symm
  · obtain ⟨c⟩ := c.cell
    -- the homotopy between the first components
    have m : (b ≫ S.e) ≫ e = d := by rw [Category.assoc, h]
    have m' : (b' ≫ S.e) ≫ e = d := by rw [Category.assoc, h']
    obtain ⟨k, hk⟩ := hε.full d _ _ m m'
      (c.push (Cell.isOver_base q f) (hval h rfl m) (hval h' rfl m'))
    obtain ⟨b'', hb'', D, hD⟩ := Cell.exists_lift_path S.e b rfl k
    have h'' : b'' ≫ S.e ≫ e = d := by rw [← Category.assoc, hb'', m']
    -- the second components are homotopic over the same first component
    have key : Ho q (valueAt ν d b'' h'') (valueAt ν d b' h') := by
      refine Cell.ho_of_push_eq_refl (p := f) ((valueCell ν hν h h'' D).symm ◇ c)
        (hval h'' hb'' m') (hval h' rfl m') ?_
      rw [Cell.push_trans _ _ _ _ (hval h rfl m), Cell.push_symm,
        push_valueCell_of_comp hε.over hν hq h h'' rfl hb'' m m', hD, hk, Cell.symm_trans]
    obtain ⟨key⟩ := key.cell
    have last : Ho S.e b'' b' := by
      refine S.ext b'' b' h'' h' hb'' ?_
      refine (Cell.pull (Fp.isPullback ε q).flip ?_ (Category.assoc _ _ _) (Category.assoc _ _ _)
        key).ho
      rw [Category.assoc, Category.assoc, hν₁]
      exact Fp.ext (by simp [hb'']) (by simp)
    obtain ⟨last⟩ := last.cell
    exact D.ho.trans (last.weaken e).ho

/-- The evaluation of the functions into `Z`: a point `b` of `E'` over `a` in `E` gives a section of
`Z` over the values of `a`. -/
noncomputable def pairsEvaluation (ε : Fp e g ⟶ Y) (ε' : Fp e' (Fp.fst e g) ⟶ Fp ε q) :
    Fp (e' ≫ e) g ⟶ Z :=
  Fp.lift (Fp.fst _ _) (Fp.base e' e g) (by simp) ≫ ε' ≫ Fp.snd ε q

/-- **The Pi-type of a composite.**  Let `E` be a Pi-type of `Y` along `g`, and `E'` the Pi-type of
the pullback of `q : Z ⟶ Y` along the evaluation of `E`, taken along `E ×_J I ⟶ E`.  If all ordinary
homotopy Pi-types exist, then `E'` is a Pi-type of `Z` along `g`. -/
theorem IsPi.comp (hC : HasPi C) {ε : Fp e g ⟶ Y} (hε : IsPi e g f ε)
    {ε' : Fp e' (Fp.fst e g) ⟶ Fp ε q} (hε' : IsPi e' (Fp.fst e g) (Fp.fst ε q) ε') :
    IsPi (e' ≫ e) g (q ≫ f) (pairsEvaluation ε ε') := by
  have h : pairsEvaluation ε ε' = (hε'.piOver (Fp.isPullback e g)).ev ≫ Fp.snd ε q := by
    simp only [pairsEvaluation, IsPi.piOver, Category.assoc]
    congr 2
  rw [h]
  exact (hε.isStrongPi hC).comp_piOver (hε'.piOver (Fp.isPullback e g))

/-- Under the same assumption, the Pi-type of the composite is strong. -/
theorem IsPi.isStrongPi_comp (hC : HasPi C) {ε : Fp e g ⟶ Y} (hε : IsPi e g f ε)
    {ε' : Fp e' (Fp.fst e g) ⟶ Fp ε q} (hε' : IsPi e' (Fp.fst e g) (Fp.fst ε q) ε') :
    IsStrongPi (e' ≫ e) g (q ≫ f) (pairsEvaluation ε ε') := (hε.comp hC hε').isStrongPi hC

end Composite

/-! ## Exponentials -/

/-- Isomorphic families have the same Pi-types, also if the bases of the families are only
isomorphic. -/
noncomputable def PiOver.ofIso {J J₀ I₀ I I' X X' : C} {j : J ⟶ J₀} {g₀ : I₀ ⟶ J₀} [IsFib g₀]
    {i₁ : I ⟶ J} {i₂ : I ⟶ I₀} {f : X ⟶ I} [IsFib f] (S : PiOver j g₀ i₁ i₂ f) {i₁' : I' ⟶ J}
    {i₂' : I' ⟶ I₀} {f' : X' ⟶ I'} [IsFib f'] {φ : X ⟶ X'} {ψ : X' ⟶ X} {k : I ⟶ I'} {k' : I' ⟶ I}
    (φψ : φ ≫ ψ = 𝟙 X) (ψφ : ψ ≫ φ = 𝟙 X') (hφ : φ ≫ f' = f ≫ k) (hψ : ψ ≫ f = f' ≫ k')
    (h₁ : k ≫ i₁' = i₁) (h₂ : k ≫ i₂' = i₂) (h₁' : k' ≫ i₁ = i₁') (h₂' : k' ≫ i₂ = i₂') :
    PiOver j g₀ i₁' i₂' f' where
  E := S.E
  e := S.e
  fib := S.fib
  ev := S.ev ≫ φ
  ev₁ := by rw [Category.assoc, reassoc_of% hφ, h₁, S.ev₁]
  ev₂ := by rw [Category.assoc, reassoc_of% hφ, h₂, S.ev₂]
  exists_lam {T} d δ hδ x m₁ m₂ := by
    obtain ⟨a, h, c⟩ := S.exists_lam d hδ (x ≫ ψ)
      (by rw [Category.assoc, reassoc_of% hψ, h₁', m₁])
      (by rw [Category.assoc, reassoc_of% hψ, h₂', m₂])
    refine ⟨a, h, ?_⟩
    have := c.post (p' := f') φ k hφ
    simpa only [Category.assoc, ψφ, Category.comp_id] using this
  ext {T} a a' δ h h' l c := by
    refine S.ext a a' h h' l ?_
    have := c.post (p' := f) ψ k' hψ
    simpa only [Category.assoc, φψ, Category.comp_id] using this

/-- A Pi-type of the constant family `Y` along the map from `X` to the terminal object is an
exponential of `X` and `Y`. -/
theorem IsPi.isExponential {E X Y : C} {e : E ⟶ 𝟙_ C} [IsFib e] {f : X ⊗ Y ⟶ X} [IsFib f]
    (hf : f = fst X Y) {ε : Fp e (toUnit X) ⟶ X ⊗ Y} (hε : IsPi e (toUnit X) f ε) :
    IsExponential (toFp e X ≫ ε ≫ snd X Y) := by
  subst hf
  obtain rfl : e = toUnit E := toUnit_unique _ _
  have v : ∀ {T : C} (d : T ⟶ 𝟙_ C) (a : T ⟶ E) (h),
      toFp d X ≫ valueAt ε d a h ≫ snd X Y = (a ▷ X) ≫ toFp (toUnit E) X ≫ ε ≫ snd X Y := by
    intro T d a h
    simp only [valueAt, ← Category.assoc]
    congr 2
    exact Fp.ext (by simp [toFp]) (by simp [toFp])
  have v' : ∀ {T : C} (d : T ⟶ 𝟙_ C) (a : T ⟶ E) (h), valueAt ε d a h ≫ snd X Y =
      lift (Fp.fst d (toUnit X)) (Fp.snd _ _) ≫ (a ▷ X) ≫ toFp (toUnit E) X ≫ ε ≫ snd X Y := by
    intro T d a h
    rw [← v d a h, ← Category.assoc]
    refine ((congrArg (· ≫ valueAt ε d a h ≫ snd X Y) (?_ : _ = 𝟙 _)).trans
      (Category.id_comp _)).symm
    exact Fp.ext (by simp [toFp]) (by simp [toFp])
  refine ⟨fun T h => ?_, fun T a a' h => ?_⟩
  · obtain ⟨a, l, c⟩ := hε.exists_lam (toUnit T)
      (lift (Fp.snd _ _) (lift (Fp.fst _ _) (Fp.snd _ _) ≫ h)) (lift_fst _ _)
    refine ⟨a, homotopic_iff_ho.2 ?_⟩
    have := (c.post (p' := toUnit Y) (snd X Y) (toUnit X) (toUnit_unique _ _)).pre (toFp _ X)
    have w : toFp (toUnit T) X ≫ lift (Fp.fst _ _) (Fp.snd _ _) = 𝟙 _ := by ext <;> simp [toFp]
    rw [v, lift_snd, reassoc_of% w] at this
    exact this
  · refine homotopic_iff_ho.2 (hε.ext (toUnit T) a a' (toUnit_unique _ _) (toUnit_unique _ _) ?_)
    obtain ⟨c⟩ := ((homotopic_iff_ho.1 h).pre
      (lift (Fp.fst (toUnit T) (toUnit X)) (Fp.snd _ _))).cell
    have o : ∀ a h, valueAt ε (toUnit T) a h ≫ fst X Y = Fp.snd _ _ := fun a h => by
      rw [valueAt, Category.assoc, hε.over, Fp.lift_snd]
    exact (Cell.pull (isPullback_snd X Y) ((o _ _).trans (o _ _).symm) (v' _ _ _) (v' _ _ _) c).ho

theorem isFib_whiskerLeft {Y Z : C} (X : C) (p : Z ⟶ Y) [IsFib p] : IsFib (X ◁ p) := by
  have sq : IsPullback (X ◁ p) (snd X Z) (snd X Y) p :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst _ _) s.snd)
      (fun s => by ext <;> simp [s.condition]) (fun s => by simp)
      fun s m h h' => by ext <;> simp [← h, ← h']⟩⟩
  exact ⟨PathCategory.fib_pullback sq IsFib.out⟩

/-- **The exponential of a fibration.**  Let `ε : E ⊗ X ⟶ Y` be an exponential and `p : Z ⟶ Y` a
fibration.  If all ordinary homotopy Pi-types exist, then the Pi-type of the pullback of `p` along
`ε`, taken along `E ⊗ X ⟶ E`, is an exponential of `X` and `Z`.  This is the construction of van den
Berg and Moerdijk, arXiv:1603.02456, Proposition 5.5. -/
theorem IsExponential.of_isPi (hC : HasPi C) {E X Y Z E' : C} {ε : E ⊗ X ⟶ Y}
    (hε : IsExponential ε) {p : Z ⟶ Y} [IsFib p] {e' : E' ⟶ E} [IsFib e']
    {ε' : Fp e' (fst E X) ⟶ Fp ε p} (hε' : IsPi e' (fst E X) (Fp.fst ε p) ε') :
    IsExponential (Fp.lift (fst E' X) (e' ▷ X) (by simp) ≫ ε' ≫ Fp.snd ε p) := by
  have := isFib_whiskerLeft X p
  let k : E ⊗ X ⟶ Fp (toUnit E) (toUnit X) := toFp (toUnit E) X
  let k' : Fp (toUnit E) (toUnit X) ⟶ E ⊗ X := lift (Fp.fst _ _) (Fp.snd _ _)
  have kk' : k ≫ k' = 𝟙 _ := by ext <;> simp [k, k', toFp]
  have k'k : k' ≫ k = 𝟙 _ := Fp.ext (by simp [k, k', toFp]) (by simp [k, k', toFp])
  let φ : Fp ε p ⟶ Fp (familyEvaluation ε) (X ◁ p) := Fp.lift (Fp.fst ε p ≫ k)
    (lift (Fp.fst ε p ≫ snd E X) (Fp.snd ε p)) (by
      rw [Category.assoc]
      ext
      · simp [familyEvaluation, k, toFp]
      · rw [Category.assoc, Category.assoc, familyEvaluation_snd]
        change Fp.fst ε p ≫ k ≫ k' ≫ ε = _
        rw [reassoc_of% kk', Fp.w]; simp)
  let ψ : Fp (familyEvaluation ε) (X ◁ p) ⟶ Fp ε p := Fp.lift (Fp.fst _ _ ≫ k')
    (Fp.snd _ _ ≫ snd X Z) (by
      have := Fp.w (familyEvaluation ε) (X ◁ p) =≫ snd X Y
      rw [Category.assoc, familyEvaluation_snd] at this
      rw [Category.assoc, this]; simp)
  have hs : Fp.snd (familyEvaluation ε) (X ◁ p) ≫ fst X Z = Fp.fst _ _ ≫ Fp.snd _ _ := by
    have := Fp.w (familyEvaluation ε) (X ◁ p) =≫ fst X Y
    simpa [familyEvaluation] using this.symm
  have φψ : φ ≫ ψ = 𝟙 _ := Fp.ext (by simp [φ, ψ, kk']) (by simp [φ, ψ])
  have ψφ : ψ ≫ φ = 𝟙 _ := Fp.ext (by simp [φ, ψ, k'k])
    (by ext
        · simp [φ, ψ, k', hs]
        · simp [φ, ψ])
  let S := (hε'.piOver (isPullback_snd E X).flip).ofIso (i₁' := Fp.fst _ _) (i₂' := Fp.snd _ _)
    φψ ψφ (k := k) (k' := k') (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    (Fp.lift_snd _ _ _) (lift_fst _ _) (lift_snd _ _)
  have h := ((hε.isPi.isStrongPi hC).comp_piOver S).isExponential (by simp)
  have hS : S.ev ≫ Fp.snd _ _ ≫ snd X Z =
      (hε'.piOver (isPullback_snd E X).flip).ev ≫ Fp.snd ε p := by
    refine (Category.assoc _ φ _).trans ?_
    simp only [φ, Fp.lift_snd_assoc, lift_snd]
    rfl
  rw [Category.assoc, hS] at h
  have he : Fp.lift (fst E' X) (e' ▷ X) (by simp) ≫ ε' ≫ Fp.snd ε p = toFp (e' ≫ toUnit E) X ≫
      (hε'.piOver (isPullback_snd E X).flip).ev ≫ Fp.snd ε p := by
    simp only [IsPi.piOver, ← Category.assoc]
    congr 2
    exact Fp.ext (by simp [toFp]) (by
      refine (isPullback_snd E X).flip.hom_ext ?_ ?_
      · simp [toFp]
      · simp [toFp])
  rw [he]
  exact h

/-- **The exponential of a fibration is strong.** -/
theorem IsExponential.isStrongExponential_of_isPi (hC : HasPi C) {E X Y Z E' : C} {ε : E ⊗ X ⟶ Y}
    (hε : IsExponential ε) {p : Z ⟶ Y} [IsFib p] {e' : E' ⟶ E} [IsFib e']
    {ε' : Fp e' (fst E X) ⟶ Fp ε p} (hε' : IsPi e' (fst E X) (Fp.fst ε p) ε') :
    IsStrongExponential (Fp.lift (fst E' X) (e' ▷ X) (by simp) ≫ ε' ≫ Fp.snd ε p) :=
  (hε.of_isPi hC hε').isStrongExponential hC

end ComputationalPaths.PathCategories
