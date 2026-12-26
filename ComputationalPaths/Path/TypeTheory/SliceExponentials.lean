/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.HomotopyPi

/-!
# Function spaces over an object of a path category

The slice of a path category over `I` has the fibrations into `I` as objects.  It is a path category
too, with the homotopies over `I`.  `IsSliceExponential e x y ε` says that the fibration `e : E ⟶ I`
is an ordinary homotopy exponential of the fibrations `x : X ⟶ I` and `y : Y ⟶ I` in this slice.
The definition writes out the pullbacks and the homotopies over `I`, so it does not mention the
slice.  As in the slice, only fibrations into `I` test it.

`HasSliceExponentials C` says that every two fibrations into the same object have such an
exponential.

* `isPi_of_fibrations`: **it is enough to test a homotopy Pi-type on fibrations**.  Van den Berg and
  Moerdijk note this for exponentials (arXiv:1603.02456, Remark 5.3).  The proof uses that a weak
  equivalence with a retraction that is a fibration stays a weak equivalence after a pullback along
  a fibration (`isWeq_base`).
* `IsSliceExponential.isPi`: an exponential over `I` is an ordinary homotopy Pi-type of the constant
  family `X ×_I Y` over `X`.
* `HasPi.hasSliceExponentials`: if all ordinary homotopy Pi-types exist, so do these exponentials.

The rest of the file is about using these exponentials over a changed base (`ExpOver`), in the same
way as `PiOver`.  The values are points of `Y`, so no point of a family has to be moved along a
path.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Tests on fibrations -/

theorem isWeq_of_ho_id {X Z : C} {p : X ⟶ Z} [IsFib p] {k : X ⟶ X} (h : Ho p k (𝟙 X)) :
    IsWeq k := by
  obtain ⟨H, rfl, h'⟩ := h
  have : IsWeq H := isWeq_of_section h'
  infer_instance

/-- **A pullback of a weak equivalence along a fibration is a weak equivalence**, if the weak
equivalence is a section of a fibration. -/
theorem isWeq_base {T Q P : C} (w : T ⟶ Q) {r : Q ⟶ T} [IsFib r] [IsWeq r] (h : w ≫ r = 𝟙 T)
    (p : P ⟶ Q) [IsFib p] : IsWeq (Fp.snd w p) := by
  -- move a point of `P` along a path of `Q`
  obtain ⟨m, hm, k⟩ := exists_extension (p := p) (based r p) (Fp.snd p (Pa.s r) ≫ Pa.t r) (𝟙 P)
    (by simp)
  obtain ⟨H, hs, ht⟩ := ho_of_acyclic (p := r) (x := 𝟙 Q) (x' := r ≫ w)
    (by rw [Category.assoc, h, Category.id_comp, Category.comp_id])
  let y : P ⟶ P := Fp.lift (𝟙 P) (p ≫ H) (by simp [hs]) ≫ m
  have hy : y ≫ p = p ≫ r ≫ w := by simp [y, hm, ht]
  let i : P ⟶ Fp w p := Fp.lift (p ≫ r) y (by rw [hy, Category.assoc])
  -- the moved point is homotopic to the old one
  have k₁ : Ho (p ≫ r) y (𝟙 P) := by
    have := exists_path_of_weq (p := p ≫ r) (based r p) (x := m) (x' := Fp.fst _ _)
      (by rw [reassoc_of% hm, ← Pa.s_p, Fp.w_assoc])
      (by
        rw [based_fst]
        simpa using k.post (p' := p ≫ r) (𝟙 P) r (Category.id_comp _))
    have := this.pre (Fp.lift (𝟙 P) (p ≫ H) (by simp [hs]))
    rwa [Fp.lift_fst] at this
  -- over `T` it is homotopic to the old one over `Q`
  have k₂ : Ho p (Fp.snd w p ≫ y) (Fp.snd w p) := by
    let κ : Fp (p ≫ r) r ⟶ Fp r r := Fp.base p r r
    let m' : Fp κ (Pa.m r) ⟶ P := Fp.lift (Fp.fst _ _ ≫ Fp.fst _ _) (Fp.snd _ _)
      (by rw [← Pa.m_fst, ← Category.assoc (Fp.snd _ _), ← Fp.w]; simp [κ]) ≫ m
    have hm' : m' ≫ p = Fp.fst _ _ ≫ Fp.snd _ _ := by
      simp only [m', Category.assoc, hm, Fp.lift_snd_assoc]
      rw [← Pa.m_snd, ← Category.assoc, ← Fp.w]; simp [κ]
    have e : Fp.fst w p ≫ w = Fp.snd w p ≫ p := Fp.w _ _
    have e' : Fp.fst w p ≫ w ≫ r = Fp.fst w p := by rw [h, Category.comp_id]
    have hκ : Ho (Pa.m r) (Fp.snd w p ≫ p ≫ H) (Fp.snd w p ≫ p ≫ Pa.r r) := by
      have : IsWeq (Pa.m r) := by
        have : IsWeq (Fp.lift (𝟙 Q) (𝟙 Q) rfl : Q ⟶ Fp r r) :=
          isWeq_of_section (Fp.lift_fst _ _ _)
        refine isWeq_of_comp_left (Pa.r r) _ ?_
        rw [Pa.r_m]; exact this
      refine ho_of_acyclic (Fp.ext ?_ ?_)
      · simp [hs]
      · simp only [Category.assoc, Pa.m_snd, ht, Pa.r_t]
        rw [← reassoc_of% e, ← reassoc_of% e, reassoc_of% h, Category.comp_id]
    obtain ⟨c⟩ := hκ.cell
    let q : Fp w p ⟶ Fp (p ≫ r) r := Fp.lift (Fp.snd w p) (Fp.snd w p ≫ p) (by simp)
    let z : Fp w p ⟶ Fp κ (Pa.m r) := Fp.lift q (Fp.snd w p ≫ p ≫ H) (Fp.ext (by simp [q, κ, hs])
      (by
        simp only [Category.assoc, Pa.m_snd, ht, q, κ, Fp.base_snd, Fp.lift_snd]
        rw [← reassoc_of% e, ← e, reassoc_of% h]))
    let z' : Fp w p ⟶ Fp κ (Pa.m r) := Fp.lift q (Fp.snd w p ≫ p ≫ Pa.r r)
      (Fp.ext (by simp [q, κ]) (by simp [q, κ]))
    obtain ⟨d, -⟩ := Cell.exists_pull (Fp.isPullback κ (Pa.m r)).flip (y := z) (y' := z')
      (by simp [z, z']) (Fp.lift_snd _ _ _) (Fp.lift_snd _ _ _) c
    have := d.ho.post (p' := p) m' (Fp.snd _ _) hm'
    have e₁ : z ≫ m' = Fp.snd w p ≫ y := by
      simp only [z, m', y, ← Category.assoc]; congr 1
      exact Fp.ext (by simp [q]) (by simp)
    have e₂ : z' ≫ m' = Fp.snd w p ≫ based r p ≫ m := by
      simp only [z', m', ← Category.assoc]; congr 1
      exact Fp.ext (by simp [q]) (by simp)
    rw [e₁, e₂] at this
    exact this.trans (by simpa using k.pre (Fp.snd w p))
  -- so `i` is an inverse up to homotopy
  have w₁ : IsWeq (i ≫ Fp.snd w p) := by rw [Fp.lift_snd]; exact isWeq_of_ho_id k₁
  have w₂ : IsWeq (Fp.snd w p ≫ i) := by
    obtain ⟨c⟩ := k₂.cell
    refine isWeq_of_ho_id (p := Fp.fst w p) (Cell.pull (Fp.isPullback w p).flip ?_ (z := _)
      (z' := _) ?_ (Category.id_comp _) c).ho
    · simp only [i, Category.assoc, Fp.lift_fst, Category.id_comp]
      rw [← Fp.w_assoc, h, Category.comp_id]
    · simp [i]
  exact ⟨(PathCategory.two_of_six (Fp.snd w p) i (Fp.snd w p) w₂.out w₁.out).1⟩

section Fibrations

variable {E J I X T : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]

omit [IsFib e] in
/-- The value of a restricted point. -/
theorem comp_valueAt {S : C} (ε : Fp e g ⟶ X) (σ : S ⟶ T) {d : T ⟶ J} {δ : S ⟶ J} (hδ : σ ≫ d = δ)
    (a : T ⟶ E) (h : a ≫ e = d) : Fp.lift (Fp.fst δ g ≫ σ) (Fp.snd δ g)
      (by rw [Category.assoc, hδ, Fp.w]) ≫ valueAt ε d a h =
        valueAt ε δ (σ ≫ a) (by rw [Category.assoc, h, hδ]) := by
  simp only [valueAt, ← Category.assoc]; congr 1
  exact Fp.ext (by simp) (by simp)

/-- **It is enough to test a homotopy Pi-type on fibrations.** -/
theorem isPi_of_fibrations {ε : Fp e g ⟶ X} (over : ε ≫ f = Fp.snd e g)
    (exists_lam : ∀ {T : C} (d : T ⟶ J) [IsFib d] (x : Fp d g ⟶ X), x ≫ f = Fp.snd d g →
      ∃ (a : T ⟶ E) (h : a ≫ e = d), Ho f (valueAt ε d a h) x)
    (ext : ∀ {T : C} (d : T ⟶ J) [IsFib d] (a a' : T ⟶ E) (h : a ≫ e = d) (h' : a' ≫ e = d),
      Ho f (valueAt ε d a h) (valueAt ε d a' h') → Ho e a a') : IsPi e g f ε := by
  -- a test map is a weak equivalence `w`, followed by a fibration `q`
  have weq : ∀ {T Q : C} {w : T ⟶ Q} {r : Q ⟶ T} [IsFib r] [IsWeq r] (_ : w ≫ r = 𝟙 T) {q : Q ⟶ J}
      {d : T ⟶ J} (hd : w ≫ q = d), IsWeq (Fp.lift (Fp.fst d g ≫ w) (Fp.snd d g)
        (by rw [Category.assoc, hd, Fp.w]) : Fp d g ⟶ Fp q g) := by
    intro T Q w r _ _ h q d hd
    subst hd
    let i : Fp (w ≫ q) g ⟶ Fp w (Fp.fst q g) := Fp.lift (Fp.fst _ _)
      (Fp.lift (Fp.fst _ _ ≫ w) (Fp.snd _ _) (by rw [Category.assoc, Fp.w])) (by simp)
    have : IsIso i := ⟨Fp.lift (Fp.fst _ _) (Fp.snd _ _ ≫ Fp.snd _ _)
      (by rw [Fp.w_assoc, Fp.w, Category.assoc]), Fp.ext (by simp [i]) (by simp [i]),
      Fp.ext (by simp [i]) (Fp.ext (by simp [i, Fp.w]) (by simp [i]))⟩
    have := isWeq_of_isIso i
    have := isWeq_base w h (Fp.fst q g)
    have e : (Fp.lift (Fp.fst (w ≫ q) g ≫ w) (Fp.snd (w ≫ q) g)
      (by rw [Category.assoc, Fp.w]) : _ ⟶ Fp q g) = i ≫ Fp.snd _ _ := by simp [i]
    rw [e]; infer_instance
  refine ⟨⟨over, fun {T} d x hx => ?_⟩, fun {T} d a a' h h' k => ?_⟩
  · obtain ⟨Q, w, r, q, hr, hr', hq, l, hd⟩ := exists_factorization_section d
    have hl : (Fp.fst d g ≫ w) ≫ q = Fp.snd d g ≫ g := by rw [Category.assoc, hd, Fp.w]
    have := weq l hd
    obtain ⟨x', hx', k⟩ := exists_extension (p := f) (Fp.lift (Fp.fst d g ≫ w) (Fp.snd d g) hl)
      (Fp.snd q g) x (by rw [hx, Fp.lift_snd])
    obtain ⟨a, h, k'⟩ := exists_lam q x' hx'
    refine ⟨w ≫ a, by rw [Category.assoc, h, hd], ?_⟩
    rw [← comp_valueAt ε w hd a h]
    exact (k'.pre _).trans k
  · obtain ⟨Q, w, r, q, hr, hr', hq, l, hd⟩ := exists_factorization_section d
    have hw : IsWeq w := isWeq_of_section l
    have hl : (Fp.fst d g ≫ w) ≫ q = Fp.snd d g ≫ g := by rw [Category.assoc, hd, Fp.w]
    have := weq l hd
    obtain ⟨b, hb, m⟩ := exists_extension (p := e) w q a (by rw [h, hd])
    obtain ⟨b', hb', m'⟩ := exists_extension (p := e) w q a' (by rw [h', hd])
    have value : ∀ {c : T ⟶ E} {b : Q ⟶ E} (hb : b ≫ e = q) (h : c ≫ e = d) (_ : Ho e (w ≫ b) c),
        Ho f (valueAt ε d (w ≫ b) (by rw [Category.assoc, hb, hd])) (valueAt ε d c h) :=
      fun hb h m => by
        obtain ⟨c⟩ := m.cell
        exact (valueCell ε over (by rw [Category.assoc, hb, hd]) h c).ho
    have key : Ho f (valueAt ε q b hb) (valueAt ε q b' hb') := by
      refine exists_path_of_weq (Fp.lift (Fp.fst d g ≫ w) (Fp.snd d g)
        hl) ?_ ?_
      · simp only [valueAt, Category.assoc, over, Fp.lift_snd]
      · rw [comp_valueAt ε w hd b hb, comp_valueAt ε w hd b' hb']
        exact (value hb h m).trans (k.trans (value hb' h' m').symm)
    exact m.symm.trans (((ext q b b' hb hb' key).pre w).trans m')

end Fibrations

/-! ## Exponentials over an object -/

section Slice

variable {E X Y I : C} (e : E ⟶ I) [IsFib e] (x : X ⟶ I) [IsFib x] (y : Y ⟶ I) [IsFib y]

/-- `ε : E ×_I X ⟶ Y` makes the fibration `e : E ⟶ I` an *ordinary homotopy exponential* of `x` and
`y` in the slice over `I`: for every fibration `d : T ⟶ I`, each map `T ×_I X ⟶ Y` over `I` is
homotopic over `I` to the value of a map `T ⟶ E` over `I`, and maps with homotopic values are
homotopic. -/
structure IsSliceExponential (ε : Fp e x ⟶ Y) : Prop where
  over : ε ≫ y = Fp.fst e x ≫ e
  exists_lam {T : C} (d : T ⟶ I) [IsFib d] (h : Fp d x ⟶ Y) (hh : h ≫ y = Fp.fst d x ≫ d) :
    ∃ (a : T ⟶ E) (l : a ≫ e = d), Ho y (valueAt ε d a l) h
  ext {T : C} (d : T ⟶ I) [IsFib d] (a a' : T ⟶ E) (l : a ≫ e = d) (l' : a' ≫ e = d) :
    Ho y (valueAt ε d a l) (valueAt ε d a' l') → Ho e a a'

variable {x y} in
omit [IsFib e] [IsFib y] in
theorem isOver_slice {ε : Fp e x ⟶ Y} (hε : ε ≫ y = Fp.fst e x ≫ e) :
    IsOver (Fp.snd e x) y ε := ⟨x, by rw [hε, Fp.w]⟩

variable {e x y} in
/-- The value of a homotopy between two points of an exponential over `I`. -/
noncomputable def sliceValueCell (ε : Fp e x ⟶ Y) (hε : ε ≫ y = Fp.fst e x ≫ e) {T : C}
    {d : T ⟶ I} {a a' : T ⟶ E} (l : a ≫ e = d) (l' : a' ≫ e = d) (c : Cell e a a') :
    Cell y (valueAt ε d a l) (valueAt ε d a' l') :=
  (Cell.pull (Fp.isPullback e x) (by simp) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    (c.res (Fp.fst d x) rfl rfl)).push (isOver_slice e hε) rfl rfl

/-- `ε` makes `e` a *strong homotopy exponential* of `x` and `y` in the slice over `I`: every
homotopy over `I` between the values of two maps is the value of a homotopy between them. -/
structure IsStrongSliceExponential (ε : Fp e x ⟶ Y) : Prop where
  over : ε ≫ y = Fp.fst e x ≫ e
  exists_lam {T : C} (d : T ⟶ I) [IsFib d] (h : Fp d x ⟶ Y) (hh : h ≫ y = Fp.fst d x ≫ d) :
    ∃ (a : T ⟶ E) (l : a ≫ e = d), Ho y (valueAt ε d a l) h
  full {T : C} (d : T ⟶ I) [IsFib d] (a a' : T ⟶ E) (l : a ≫ e = d) (l' : a' ≫ e = d)
    (c : Cell y (valueAt ε d a l) (valueAt ε d a' l')) :
    ∃ k : Cell e a a', sliceValueCell ε over l l' k = c

theorem IsStrongSliceExponential.isSliceExponential {ε : Fp e x ⟶ Y}
    (h : IsStrongSliceExponential e x y ε) : IsSliceExponential e x y ε :=
  ⟨h.over, h.exists_lam, fun d _ a a' l l' k => by
    obtain ⟨c⟩ := k.cell; obtain ⟨c, -⟩ := h.full d a a' l l' c; exact c.ho⟩

variable (C) in
/-- Every two fibrations into the same object `I` have an ordinary homotopy exponential in the slice
over `I`. -/
def HasSliceExponentials : Prop := ∀ {X Y I : C} (x : X ⟶ I) (y : Y ⟶ I) [IsFib x] [IsFib y],
  ∃ (E : C) (e : E ⟶ I) (_ : IsFib e) (ε : Fp e x ⟶ Y), IsSliceExponential e x y ε

variable {e x y}

/-- The evaluation, as a map to the constant family `X ×_I Y` over `X`. -/
noncomputable def pairEvaluation (ε : Fp e x ⟶ Y) (h : ε ≫ y = Fp.fst e x ≫ e) :
    Fp e x ⟶ Fp x y := Fp.lift (Fp.snd e x) ε (by rw [h, Fp.w])

omit [IsFib e] in
@[reassoc (attr := simp)] theorem pairEvaluation_fst (ε : Fp e x ⟶ Y) (h) :
    pairEvaluation (y := y) ε h ≫ Fp.fst x y = Fp.snd e x := Fp.lift_fst _ _ _

omit [IsFib e] in
@[reassoc (attr := simp)] theorem pairEvaluation_snd (ε : Fp e x ⟶ Y) (h) :
    pairEvaluation (y := y) ε h ≫ Fp.snd x y = ε := Fp.lift_snd _ _ _

omit [IsFib e] in
theorem valueAt_pairEvaluation (ε : Fp e x ⟶ Y) (h : ε ≫ y = Fp.fst e x ≫ e) {T : C} (d : T ⟶ I)
    (a : T ⟶ E) (l) : valueAt (pairEvaluation ε h) d a l ≫ Fp.snd x y = valueAt ε d a l := by
  rw [valueAt, Category.assoc, pairEvaluation_snd, valueAt]

omit [IsFib e] in
theorem valueAt_pairEvaluation_fst (ε : Fp e x ⟶ Y) (h : ε ≫ y = Fp.fst e x ≫ e) {T : C}
    (d : T ⟶ I) (a : T ⟶ E) (l) :
    valueAt (pairEvaluation ε h) d a l ≫ Fp.fst x y = Fp.snd d x := by
  rw [valueAt, Category.assoc, pairEvaluation_fst, Fp.lift_snd]

/-- The two ways to take the value of a homotopy agree. -/
theorem push_valueCell_pairEvaluation (ε : Fp e x ⟶ Y) (h : ε ≫ y = Fp.fst e x ≫ e) {T : C}
    {d : T ⟶ I} {a a' : T ⟶ E} (l : a ≫ e = d) (l' : a' ≫ e = d) (c : Cell e a a') :
    (valueCell (pairEvaluation ε h) (pairEvaluation_fst ε h) l l' c).push
      (Cell.isOver_of_isPullback (Fp.isPullback x y).flip)
      (valueAt_pairEvaluation ε h d a l) (valueAt_pairEvaluation ε h d a' l') =
        sliceValueCell ε h l l' c := by
  have o : IsOver (Fp.snd e x) y (pairEvaluation ε h ≫ Fp.snd x y) := by
    rw [pairEvaluation_snd]; exact isOver_slice e h
  exact (Cell.push_push _ _ _ _ _ _ _ o).trans (Cell.push_congr (pairEvaluation_snd ε h) _ _ _ _)

/-- **An exponential over `I` is a homotopy Pi-type of a constant family**, tested on all maps. -/
theorem IsSliceExponential.isPi {ε : Fp e x ⟶ Y} (hε : IsSliceExponential e x y ε) :
    IsPi e x (Fp.fst x y) (pairEvaluation ε hε.over) := by
  refine isPi_of_fibrations (pairEvaluation_fst _ _) (fun {T} d _ h hh => ?_)
    fun {T} d _ a a' l l' k => ?_
  · obtain ⟨a, l, k⟩ := hε.exists_lam d (h ≫ Fp.snd x y)
      (by rw [Category.assoc, ← Fp.w, reassoc_of% hh, Fp.w])
    obtain ⟨c⟩ := k.cell
    exact ⟨a, l, (Cell.pull (Fp.isPullback x y).flip
      ((valueAt_pairEvaluation_fst ε hε.over d a l).trans hh.symm)
      (valueAt_pairEvaluation ε hε.over d a l) rfl c).ho⟩
  · have := k.post (p' := y) (Fp.snd x y) x (Fp.w _ _).symm
    rw [valueAt_pairEvaluation, valueAt_pairEvaluation] at this
    exact hε.ext d a a' l l' this

/-- A homotopy Pi-type of a constant family is an exponential over `I`. -/
theorem IsPi.isSliceExponential {ε : Fp e x ⟶ Fp x y} (hε : IsPi e x (Fp.fst x y) ε) :
    IsSliceExponential e x y (ε ≫ Fp.snd x y) := by
  have over : (ε ≫ Fp.snd x y) ≫ y = Fp.fst e x ≫ e := by
    rw [Category.assoc, ← Fp.w, reassoc_of% hε.over, Fp.w]
  have e₀ : pairEvaluation (ε ≫ Fp.snd x y) over = ε := Fp.ext (by simp [hε.over]) (by simp)
  refine ⟨over, fun {T} d _ h hh => ?_, fun {T} d _ a a' l l' k => ?_⟩
  · obtain ⟨a, l, k⟩ := hε.exists_lam d (Fp.lift (Fp.snd d x) h (by rw [hh, Fp.w]))
      (Fp.lift_fst _ _ _)
    have := k.post (p' := y) (Fp.snd x y) x (Fp.w _ _).symm
    rw [Fp.lift_snd] at this
    exact ⟨a, l, by simpa only [valueAt, Category.assoc] using this⟩
  · obtain ⟨c⟩ := k.cell
    refine hε.ext d a a' l l' (Cell.pull (Fp.isPullback x y).flip ?_ ?_ ?_ c).ho
    · simp only [valueAt, Category.assoc, hε.over, Fp.lift_snd]
    · simp only [valueAt, Category.assoc]
    · simp only [valueAt, Category.assoc]

theorem HasPi.hasSliceExponentials (hC : HasPi C) : HasSliceExponentials C := fun x y _ _ => by
  obtain ⟨E, e, he, ε, h⟩ := hC (Fp.fst x y) x
  exact ⟨E, e, he, _, h.isSliceExponential⟩

end Slice

section Iso

variable {E J I X X' : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]
  {f' : X' ⟶ I} [IsFib f'] {ε : Fp e g ⟶ X}

/-- An isomorphism of families over `I` carries homotopy Pi-types to homotopy Pi-types. -/
theorem IsPi.of_iso (hε : IsPi e g f ε) {φ : X ⟶ X'} {ψ : X' ⟶ X} (hφ : φ ≫ f' = f)
    (ψφ : ψ ≫ φ = 𝟙 X') (φψ : φ ≫ ψ = 𝟙 X) : IsPi e g f' (ε ≫ φ) := by
  have hψ : ψ ≫ f = f' := by rw [← hφ, reassoc_of% ψφ]
  have v : ∀ {T : C} (d : T ⟶ J) (a : T ⟶ E) (l : a ≫ e = d),
      valueAt (ε ≫ φ) d a l = valueAt ε d a l ≫ φ := fun d a l => by
    simp only [valueAt, Category.assoc]
  refine ⟨⟨by rw [Category.assoc, hφ, hε.over], ?_⟩, ?_⟩
  · intro T d z hz
    obtain ⟨a, l, m⟩ := hε.exists_lam d (z ≫ ψ) (by rw [Category.assoc, hψ, hz])
    refine ⟨a, l, ?_⟩
    have := m.post (p' := f') φ (𝟙 _) (by rw [hφ, Category.comp_id])
    rwa [Category.assoc, ψφ, Category.comp_id, ← v] at this
  · intro T d a a' l l' m
    refine hε.ext d a a' l l' ?_
    have := m.post (p' := f) ψ (𝟙 _) (by rw [hψ, Category.comp_id])
    rwa [v, v, Category.assoc, Category.assoc, φψ, Category.comp_id, Category.comp_id] at this

variable {Y : C} {t : Y ⟶ J} [IsFib t] {k : X ⟶ Y}

/-- The Pi-type of a constant family, that is, of the pullback of a fibration `t : Y ⟶ J`, is an
exponential over `J`. -/
theorem IsPi.isSliceExponential_of_constant (hε : IsPi e g f ε) (sq : IsPullback k f t g) :
    ∃ ε' : Fp e g ⟶ Y, IsSliceExponential e g t ε' :=
  ⟨_, (hε.of_iso (f' := Fp.fst g t) (φ := Fp.lift f k sq.w.symm)
    (ψ := sq.lift (Fp.snd _ _) (Fp.fst _ _) (Fp.w _ _).symm) (Fp.lift_fst _ _ _)
    (Fp.ext (by simp) (by simp)) (sq.hom_ext (by simp) (by simp))).isSliceExponential⟩

/-- A Pi-type of a constant family. -/
theorem HasSliceExponentials.exists_isPi (hC : HasSliceExponentials C) (sq : IsPullback k f t g) :
    ∃ (E : C) (e : E ⟶ J) (_ : IsFib e) (ε : Fp e g ⟶ X), IsPi e g f ε := by
  obtain ⟨E, e, he, ε, h⟩ := hC g t
  exact ⟨E, e, he, _, h.isPi.of_iso (φ := sq.lift (Fp.snd _ _) (Fp.fst _ _) (Fp.w _ _).symm)
    (ψ := Fp.lift f k sq.w.symm) (sq.lift_snd _ _ _) (sq.hom_ext (by simp) (by simp))
    (Fp.ext (by simp) (by simp))⟩

end Iso

theorem HasSliceExponentials.piOver (hC : HasSliceExponentials C) {J J₀ I₀ I X Y : C} {j : J ⟶ J₀}
    {g₀ : I₀ ⟶ J₀} [IsFib g₀] {i₁ : I ⟶ J} {i₂ : I ⟶ I₀} (sq : IsPullback i₁ i₂ j g₀) (f : X ⟶ I)
    [IsFib f] {k : X ⟶ Y} {t : Y ⟶ J} [IsFib t] (sq' : IsPullback k f t i₁) :
    Nonempty (PiOver j g₀ i₁ i₂ f) := by
  have : IsFib i₁ := ⟨PathCategory.fib_pullback sq IsFib.out⟩
  obtain ⟨E, e, _, ε, h⟩ := hC.exists_isPi sq'
  exact ⟨h.piOver sq⟩

/-! ## Exponentials over a changed base -/

/-- An ordinary homotopy exponential, in the slice over `K`, of the pullbacks of two fibrations
`g : A ⟶ J` and `t : Y ⟶ J'`.  Its points are applied to points of `A`, and the values are points of
`Y`. -/
structure ExpOver {K J J' A Y : C} (j : K ⟶ J) (g : A ⟶ J) [IsFib g] (j' : K ⟶ J') (t : Y ⟶ J')
    [IsFib t] where
  /-- The exponential. -/
  E : C
  /-- The projection. -/
  e : E ⟶ K
  fib : IsFib e
  /-- The evaluation. -/
  ev : Fp (e ≫ j) g ⟶ Y
  ev_t : ev ≫ t = Fp.fst _ _ ≫ e ≫ j'
  exists_lam {T : C} (d : T ⟶ K) {δ : T ⟶ J} (hδ : d ≫ j = δ) (x : Fp δ g ⟶ Y)
    (h : x ≫ t = Fp.fst _ _ ≫ d ≫ j') :
    ∃ (a : T ⟶ E) (h : a ≫ e = d), Ho t (Fp.lift (Fp.fst δ g ≫ a) (Fp.snd δ g)
      (by rw [Category.assoc, reassoc_of% h, hδ, Fp.w]) ≫ ev) x
  ext {T : C} (a a' : T ⟶ E) {δ : T ⟶ J} (h : a ≫ e ≫ j = δ) (h' : a' ≫ e ≫ j = δ)
    (l : a ≫ e = a' ≫ e) :
    Ho t (Fp.lift (Fp.fst δ g ≫ a) (Fp.snd δ g) (by rw [Category.assoc, h, Fp.w]) ≫ ev)
      (Fp.lift (Fp.fst δ g ≫ a') (Fp.snd δ g) (by rw [Category.assoc, h', Fp.w]) ≫ ev) →
    Ho e a a'

attribute [instance] ExpOver.fib

/-- A Pi-type of a constant family is an exponential. -/
noncomputable def PiOver.expOver {K J J' A Y I X : C} {j : K ⟶ J} {g : A ⟶ J} [IsFib g]
    {i₁ : I ⟶ K} {i₂ : I ⟶ A} {f : X ⟶ I} [IsFib f] (S : PiOver j g i₁ i₂ f)
    (sq : IsPullback i₁ i₂ j g) {j' : K ⟶ J'} {t : Y ⟶ J'} [IsFib t] {k : X ⟶ Y}
    (sq' : IsPullback k f t (i₁ ≫ j')) : ExpOver j g j' t where
  E := S.E
  e := S.e
  fib := S.fib
  ev := S.ev ≫ k
  ev_t := by rw [Category.assoc, sq'.w, reassoc_of% S.ev₁]
  exists_lam {T} d δ hδ x h := by
    let i : Fp δ g ⟶ I := sq.lift (Fp.fst _ _ ≫ d) (Fp.snd _ _) (by rw [Category.assoc, hδ, Fp.w])
    obtain ⟨a, l, m⟩ := S.exists_lam d hδ (sq'.lift x i (by simp [i, h])) (by simp [i])
      (by simp [i])
    refine ⟨a, l, ?_⟩
    have := m.post (p' := t) k (i₁ ≫ j') sq'.w
    rwa [sq'.lift_fst, Category.assoc] at this
  ext {T} a a' δ h h' l m := by
    obtain ⟨c⟩ := m.cell
    refine S.ext a a' h h' l (Cell.pull sq' (sq.hom_ext ?_ ?_) (Category.assoc _ _ _)
      (Category.assoc _ _ _) c).ho
    · simp only [Category.assoc, S.ev₁, Fp.lift_fst_assoc, l]
    · simp only [Category.assoc, S.ev₂, Fp.lift_snd]

theorem HasSliceExponentials.expOver (hC : HasSliceExponentials C) {K J J' A Y : C} (j : K ⟶ J)
    (g : A ⟶ J) [IsFib g] (j' : K ⟶ J') (t : Y ⟶ J') [IsFib t] : Nonempty (ExpOver j g j' t) := by
  have sq := Fp.isPullback j g
  obtain ⟨S⟩ := hC.piOver sq (Fp.fst (Fp.fst j g) (Fp.fst j' t)) (Fp.isPullback _ _).flip
  exact ⟨S.expOver sq (k := Fp.snd _ _ ≫ Fp.snd _ _)
    ((Fp.isPullback (Fp.fst j g) (Fp.fst j' t)).flip.paste_horiz (Fp.isPullback j' t).flip)⟩

namespace ExpOver

variable {K J J' A Y W V : C} {j : K ⟶ J} {g : A ⟶ J} [IsFib g] {j' : K ⟶ J'} {t : Y ⟶ J'} [IsFib t]
  (S : ExpOver j g j' t)

/-- The value of a point of the exponential. -/
noncomputable def app (a : W ⟶ S.E) (i : W ⟶ A) (h : a ≫ S.e ≫ j = i ≫ g) : W ⟶ Y :=
  Fp.lift a i h ≫ S.ev

theorem lift_ev (a : W ⟶ S.E) (i : W ⟶ A) (h : a ≫ S.e ≫ j = i ≫ g) :
    Fp.lift a i h ≫ S.ev = S.app a i h := rfl

@[reassoc] theorem comp_app (σ : V ⟶ W) (a : W ⟶ S.E) (i : W ⟶ A) (h : a ≫ S.e ≫ j = i ≫ g) :
    σ ≫ S.app a i h = S.app (σ ≫ a) (σ ≫ i) (by simp only [Category.assoc, h]) := by
  rw [app, app, ← Category.assoc]; congr 1; exact Fp.ext (by simp) (by simp)

theorem app_congr {a a' : W ⟶ S.E} {i i' : W ⟶ A} (ha : a = a') (hi : i = i')
    (h : a ≫ S.e ≫ j = i ≫ g) : S.app a i h = S.app a' i' (ha ▸ hi ▸ h) := by subst ha hi; rfl

@[reassoc] theorem app_t (a : W ⟶ S.E) (i : W ⟶ A) (h : a ≫ S.e ≫ j = i ≫ g) :
    S.app a i h ≫ t = a ≫ S.e ≫ j' := by rw [app, Category.assoc, S.ev_t]; simp

/-- **Every family comes from a point of the exponential.** -/
theorem exists_app {T : C} (d : T ⟶ K) {δ : T ⟶ J} (hδ : d ≫ j = δ) (x : Fp δ g ⟶ Y)
    (h : x ≫ t = Fp.fst _ _ ≫ d ≫ j') :
    ∃ (a : T ⟶ S.E) (h : a ≫ S.e = d), Nonempty (Cell t (S.app (Fp.fst δ g ≫ a) (Fp.snd δ g)
      (by rw [Category.assoc, reassoc_of% h, hδ, Fp.w])) x) := by
  obtain ⟨a, h, k⟩ := S.exists_lam d hδ x h; exact ⟨a, h, k.cell⟩

/-- **Points with homotopic values are homotopic.** -/
theorem exists_cell {T : C} {a a' : T ⟶ S.E} {δ : T ⟶ J} (h : a ≫ S.e ≫ j = δ)
    (l : a ≫ S.e = a' ≫ S.e)
    (c : Cell t (S.app (Fp.fst δ g ≫ a) (Fp.snd δ g) (by rw [Category.assoc, h, Fp.w]))
      (S.app (Fp.fst δ g ≫ a') (Fp.snd δ g)
        (by rw [Category.assoc, ← Category.assoc a', ← l, Category.assoc, h, Fp.w]))) :
    Nonempty (Cell S.e a a') :=
  (S.ext a a' h (by rw [← Category.assoc, ← l, Category.assoc, h]) l c.ho).cell

theorem isOver_ev : IsOver (Fp.base S.e j g) t S.ev :=
  ⟨Fp.fst _ _ ≫ j', by rw [S.ev_t, Fp.base_fst_assoc]⟩

/-- The value of a cell of the exponential. -/
noncomputable def appCell {a a' : W ⟶ S.E} (c : Cell S.e a a') (i : W ⟶ A)
    (h : a ≫ S.e ≫ j = i ≫ g) (h' : a' ≫ S.e ≫ j = i ≫ g) : Cell t (S.app a i h) (S.app a' i h') :=
  (c.pair j g (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) (by simp)).push S.isOver_ev
    (S.lift_ev a i h) (S.lift_ev a' i h')

theorem appCell_trans {a a' a'' : W ⟶ S.E} (c : Cell S.e a a') (d : Cell S.e a' a'') (i : W ⟶ A)
    (h h' h'') : S.appCell (c ◇ d) i h h'' = S.appCell c i h h' ◇ S.appCell d i h' h'' := by
  rw [appCell, Cell.pair_trans _ _ _ (Fp.lift_fst _ _ h') _ (by simp) (by simp),
    Cell.push_trans _ _ _ _ (S.lift_ev a' i h')]; rfl

theorem appCell_symm {a a' : W ⟶ S.E} (c : Cell S.e a a') (i : W ⟶ A) (h h') :
    S.appCell c.symm i h' h = (S.appCell c i h h').symm := by
  rw [appCell, Cell.pair_symm, Cell.push_symm]; rfl

/-- **The comparison of a family with its point is natural.** -/
theorem natural {T T₀ : C} {τ : T ⟶ T₀} [IsFib τ] {δ : T₀ ⟶ J} (d : T₀ ⟶ K) (hd : d ≫ j = δ)
    {a : T ⟶ S.E} (ha : a ≫ S.e = τ ≫ d) (hk : IsOver τ S.e a) {x : Fp (τ ≫ δ) g ⟶ Y}
    (hx : IsOver (Fp.base τ δ g) t x) (l)
    (β : Cell t (S.app (Fp.fst (τ ≫ δ) g ≫ a) (Fp.snd _ _) l) x) {z z' : W ⟶ T} (σ : Cell τ z z')
    {b b' : W ⟶ S.E} (hb : z ≫ a = b) (hb' : z' ≫ a = b') {i : W ⟶ A}
    (h : z ≫ τ ≫ δ = i ≫ g) (h' : z' ≫ τ ≫ δ = i ≫ g) (m m')
    {y y' : W ⟶ Y} (hy : Fp.lift z i h ≫ x = y) (hy' : Fp.lift z' i h' ≫ x = y') (n n') :
    S.appCell (σ.push hk hb hb') i m m' ◇ β.res (Fp.lift z' i h') n' hy' =
      β.res (Fp.lift z i h) n hy ◇ (σ.pair δ g (Fp.lift_fst z i h) (Fp.lift_fst z' i h')
        (by simp)).push hx hy hy' := by
  subst hb hb' hy hy'
  let κ : Fp (τ ≫ δ) g ⟶ Fp (S.e ≫ j) g := Fp.lift (Fp.fst _ _ ≫ a) (Fp.snd _ _) l
  have hκ₀ : IsOver (Fp.base τ δ g) (Fp.base S.e j g) κ :=
    ⟨Fp.lift (Fp.fst _ _ ≫ d) (Fp.snd _ _) (by rw [Category.assoc, hd, Fp.w]),
      Fp.ext (by simp [κ, ha]) (by simp [κ])⟩
  have hκ : IsOver (Fp.base τ δ g) t (S.app (Fp.fst (τ ≫ δ) g ≫ a) (Fp.snd _ _) l) := by
    refine ⟨Fp.fst _ _ ≫ d ≫ j', ?_⟩
    rw [app_t, Fp.base_fst_assoc, Category.assoc, reassoc_of% ha]
  have hv : IsOver (Fp.base τ δ g) S.e (κ ≫ Fp.fst _ _) :=
    ⟨Fp.fst _ _ ≫ d, by simp [κ, ha]⟩
  have hv' : IsOver (Fp.base τ δ g) S.e (Fp.fst _ _ ≫ a) := ⟨Fp.fst _ _ ≫ d, by simp [ha]⟩
  have key : S.appCell (σ.push hk rfl rfl) i m m' =
      (σ.pair δ g (Fp.lift_fst z i h) (Fp.lift_fst z' i h') (by simp)).push hκ n n' := by
    have e₁ : Fp.lift z i h ≫ κ = Fp.lift (z ≫ a) i m := Fp.ext (by simp [κ]) (by simp [κ])
    have e₂ : Fp.lift z' i h' ≫ κ = Fp.lift (z' ≫ a) i m' := Fp.ext (by simp [κ]) (by simp [κ])
    refine Eq.trans ?_ (Cell.push_push hκ₀ S.isOver_ev _ e₁ e₂ (S.lift_ev _ _ _) (S.lift_ev _ _ _)
      hκ)
    rw [appCell]
    congr 1
    refine Cell.pair_ext (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) ?_
    rw [Cell.push_pair, Cell.push_push _ _ _ _ _ _ _ hv, Cell.push_congr (Fp.lift_fst _ _ _)]
    refine Eq.trans ?_ (Cell.push_push Cell.isOver_fst hk _ (Fp.lift_fst z i h)
      (Fp.lift_fst z' i h') rfl rfl hv')
    rw [Cell.push_pair]
  rw [key]
  exact Cell.naturality hκ hx β _ _ _ _ _

end ExpOver

end ComputationalPaths.PathCategories
