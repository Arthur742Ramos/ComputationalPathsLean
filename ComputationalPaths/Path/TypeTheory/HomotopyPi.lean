/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PathCategoryCells

/-!
# Homotopy Pi-types in a path category

`IsWeakPi`, `IsPi` and `IsStrongPi` are the weak, ordinary and strong homotopy Pi-types of den
Besten, arXiv:2010.14313, Definition 4.5, for two fibrations `f : X ⟶ I` and `g : I ⟶ J`.  For every
map `d : T ⟶ J`, evaluation sends the maps `T ⟶ E` over `J`, and the cells between them, to the maps
from the pullback of `I` along `d` to `X` over `I`, and the cells between those.  This functor is
essentially surjective for a weak homotopy Pi-type.  For an ordinary one two maps with homotopic
values are also homotopic.  For a strong one evaluation is full: each cell between two values is the
value of a cell.  The cells use one path object for each fibration; `StrongChoices.lean` proves that
any other gives the same strong homotopy Pi-types.

`HasPi C` says that `C` has an ordinary homotopy Pi-type for every two composable fibrations.

The rest of the file is about using an ordinary homotopy Pi-type whose base `I ⟶ J` is a pullback of
another fibration `g₀ : I₀ ⟶ J₀` (`PiOver`).  Its points are applied to points of `I₀`.

* `PiOver.app` is the value of a point, and `PiOver.appCell` the value of a cell.
* `PiOver.exists_app` and `PiOver.exists_cell` are the two properties of an ordinary Pi-type.
* `PiOver.push_app` and `PiOver.natural` say how the values of a family of points change along a
  cell.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Definitions -/

section Def

variable {E J I X T : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]

/-- The value of a point `a` of `E` over `d`, as a map from the pullback of `I` along `d`. -/
noncomputable def valueAt (ε : Fp e g ⟶ X) (d : T ⟶ J) (a : T ⟶ E) (h : a ≫ e = d) :
    Fp d g ⟶ X :=
  Fp.lift (Fp.fst d g ≫ a) (Fp.snd d g) (by rw [Category.assoc, h, Fp.w]) ≫ ε

omit [IsFib e] [IsFib f] in
theorem isOver_evaluation {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g) : IsOver (Fp.snd e g) f ε :=
  ⟨𝟙 _, by simpa using hε⟩

/-- The value of a homotopy between two points of `E`, for an evaluation `ε` over `I`. -/
noncomputable def valueCell (ε : Fp e g ⟶ X) (hε : ε ≫ f = Fp.snd e g) {d : T ⟶ J}
    {a a' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d) (c : Cell e a a') :
    Cell f (valueAt ε d a h) (valueAt ε d a' h') :=
  (Cell.pull (Fp.isPullback e g) (by simp) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    (c.res (Fp.fst d g) rfl rfl)).push (isOver_evaluation hε) rfl rfl

variable (e g f) in
/-- `ε` makes `E` a *weak homotopy Pi-type* for `f : X ⟶ I` and `g : I ⟶ J`: for every `d : T ⟶ J`,
each section of `X` over the pullback of `I` along `d` is homotopic over `I` to the value of a map
`T ⟶ E` over `J`. -/
structure IsWeakPi (ε : Fp e g ⟶ X) : Prop where
  over : ε ≫ f = Fp.snd e g
  exists_lam {T : C} (d : T ⟶ J) (x : Fp d g ⟶ X) (hx : x ≫ f = Fp.snd d g) :
    ∃ (a : T ⟶ E) (h : a ≫ e = d), Ho f (valueAt ε d a h) x

variable (e g f) in
/-- `ε` makes `E` an (ordinary) *homotopy Pi-type*: it is a weak one, and maps with homotopic values
are homotopic. -/
structure IsPi (ε : Fp e g ⟶ X) : Prop extends IsWeakPi e g f ε where
  ext {T : C} (d : T ⟶ J) (a a' : T ⟶ E) (h : a ≫ e = d) (h' : a' ≫ e = d) :
    Ho f (valueAt ε d a h) (valueAt ε d a' h') → Ho e a a'

variable (e g f) in
/-- `ε` makes `E` a *strong homotopy Pi-type*: it is a weak one, and every homotopy between the
values of two maps is the value of a homotopy between them, up to homotopy over the end points. -/
structure IsStrongPi (ε : Fp e g ⟶ X) : Prop extends IsWeakPi e g f ε where
  full {T : C} (d : T ⟶ J) (a a' : T ⟶ E) (h : a ≫ e = d) (h' : a' ≫ e = d)
    (c : Cell f (valueAt ε d a h) (valueAt ε d a' h')) :
    ∃ k : Cell e a a', valueCell ε over h h' k = c

theorem IsStrongPi.isPi {ε : Fp e g ⟶ X} (h : IsStrongPi e g f ε) : IsPi e g f ε :=
  ⟨h.toIsWeakPi, fun d a a' l l' k => by
    obtain ⟨c⟩ := k.cell; obtain ⟨c, -⟩ := h.full d a a' l l' c; exact c.ho⟩

end Def

variable (C) in
/-- The path category has an ordinary homotopy Pi-type for every two composable fibrations. -/
def HasPi : Prop := ∀ {X I J : C} (f : X ⟶ I) (g : I ⟶ J) [IsFib f] [IsFib g],
  ∃ (E : C) (e : E ⟶ J) (_ : IsFib e) (ε : Fp e g ⟶ X), IsPi e g f ε

/-! ## Pi-types over a changed base -/

/-- An ordinary homotopy Pi-type along a pullback `i₁ : I ⟶ J` of the fibration `g₀ : I₀ ⟶ J₀`,
whose points are applied to points of `I₀`. -/
structure PiOver {J J₀ I₀ I X : C} (j : J ⟶ J₀) (g₀ : I₀ ⟶ J₀) [IsFib g₀] (i₁ : I ⟶ J)
    (i₂ : I ⟶ I₀) (f : X ⟶ I) [IsFib f] where
  /-- The Pi-type. -/
  E : C
  /-- The projection. -/
  e : E ⟶ J
  fib : IsFib e
  /-- The evaluation. -/
  ev : Fp (e ≫ j) g₀ ⟶ X
  ev₁ : ev ≫ f ≫ i₁ = Fp.fst _ _ ≫ e
  ev₂ : ev ≫ f ≫ i₂ = Fp.snd _ _
  exists_lam {T : C} (d : T ⟶ J) {δ : T ⟶ J₀} (hδ : d ≫ j = δ) (x : Fp δ g₀ ⟶ X)
    (h₁ : x ≫ f ≫ i₁ = Fp.fst _ _ ≫ d) (h₂ : x ≫ f ≫ i₂ = Fp.snd _ _) :
    ∃ (a : T ⟶ E) (h : a ≫ e = d), Ho f (Fp.lift (Fp.fst δ g₀ ≫ a) (Fp.snd δ g₀)
      (by rw [Category.assoc, reassoc_of% h, hδ, Fp.w]) ≫ ev) x
  ext {T : C} (a a' : T ⟶ E) {δ : T ⟶ J₀} (h : a ≫ e ≫ j = δ) (h' : a' ≫ e ≫ j = δ)
    (l : a ≫ e = a' ≫ e) :
    Ho f (Fp.lift (Fp.fst δ g₀ ≫ a) (Fp.snd δ g₀) (by rw [Category.assoc, h, Fp.w]) ≫ ev)
      (Fp.lift (Fp.fst δ g₀ ≫ a') (Fp.snd δ g₀) (by rw [Category.assoc, h', Fp.w]) ≫ ev) →
    Ho e a a'

attribute [instance] PiOver.fib

/-- An ordinary homotopy Pi-type for `f` and `i₁` can be applied to the points of `I₀`. -/
noncomputable def IsPi.piOver {J J₀ I₀ I X : C} {j : J ⟶ J₀} {g₀ : I₀ ⟶ J₀} [IsFib g₀] {i₁ : I ⟶ J}
    {i₂ : I ⟶ I₀} (sq : IsPullback i₁ i₂ j g₀) {f : X ⟶ I} [IsFib f] [IsFib i₁] {E : C} {e : E ⟶ J}
    [IsFib e] {ε : Fp e i₁ ⟶ X} (hε : IsPi e i₁ f ε) : PiOver j g₀ i₁ i₂ f where
  E := E
  e := e
  fib := inferInstance
  ev := Fp.lift (Fp.fst _ _) (sq.lift (Fp.fst _ _ ≫ e) (Fp.snd _ _)
    (by rw [Category.assoc, Fp.w])) (by simp) ≫ ε
  ev₁ := by rw [Category.assoc, reassoc_of% hε.over]; simp
  ev₂ := by rw [Category.assoc, reassoc_of% hε.over]; simp
  exists_lam {T} d δ hδ x h₁ h₂ := by
    let φ : Fp d i₁ ⟶ Fp δ g₀ := Fp.lift (Fp.fst _ _) (Fp.snd _ _ ≫ i₂)
      (by rw [← hδ, Fp.w_assoc, sq.w, Category.assoc])
    let ψ : Fp δ g₀ ⟶ Fp d i₁ := Fp.lift (Fp.fst _ _) (sq.lift (Fp.fst _ _ ≫ d) (Fp.snd _ _)
      (by rw [Category.assoc, hδ, Fp.w])) (by simp)
    have ψφ : ψ ≫ φ = 𝟙 _ := Fp.ext (by simp [φ, ψ]) (by simp [φ, ψ])
    obtain ⟨a, h, k⟩ := hε.exists_lam d (φ ≫ x) (sq.hom_ext
      (by rw [Category.assoc, Category.assoc, h₁]; simp [φ, Fp.w])
      (by rw [Category.assoc, Category.assoc, h₂]; simp [φ]))
    refine ⟨a, h, ?_⟩
    have := k.pre ψ
    rw [reassoc_of% ψφ, valueAt, ← Category.assoc] at this
    rw [← Category.assoc]
    convert this using 2
    refine Fp.ext (by simp [ψ]) (sq.hom_ext ?_ ?_)
    · simp [ψ, h]
    · simp [ψ]
  ext {T} a a' δ h h' l k := by
    let φ : Fp (a ≫ e) i₁ ⟶ Fp δ g₀ := Fp.lift (Fp.fst _ _) (Fp.snd _ _ ≫ i₂)
      (by rw [← h, ← Category.assoc a, Fp.w_assoc, sq.w, Category.assoc])
    refine hε.ext (a ≫ e) a a' rfl l.symm ?_
    have key : ∀ (b : T ⟶ E) (hb : b ≫ e = a ≫ e), φ ≫ Fp.lift (Fp.fst δ g₀ ≫ b) (Fp.snd δ g₀)
        (by rw [Category.assoc, reassoc_of% hb, h, Fp.w]) ≫
        Fp.lift (Fp.fst (e ≫ j) g₀) (sq.lift (Fp.fst _ _ ≫ e) (Fp.snd _ _)
          (by rw [Category.assoc, Fp.w])) (by simp) ≫ ε = valueAt ε (a ≫ e) b hb := by
      intro b hb
      simp only [valueAt, ← Category.assoc]
      congr 1
      refine Fp.ext (by simp [φ]) (sq.hom_ext ?_ ?_)
      · simp [φ, hb, Fp.w]
      · simp [φ]
    have := k.pre φ
    rwa [key a rfl, key a' l.symm] at this

theorem HasPi.piOver (hC : HasPi C) {J J₀ I₀ I X : C} {j : J ⟶ J₀} {g₀ : I₀ ⟶ J₀} [IsFib g₀]
    {i₁ : I ⟶ J} {i₂ : I ⟶ I₀} (sq : IsPullback i₁ i₂ j g₀) (f : X ⟶ I) [IsFib f] :
    Nonempty (PiOver j g₀ i₁ i₂ f) := by
  have : IsFib i₁ := ⟨PathCategory.fib_pullback sq IsFib.out⟩
  obtain ⟨E, e, _, ε, h⟩ := hC f i₁
  exact ⟨h.piOver sq⟩

/-! ## Pairs of a cell and a point -/

section Pair

variable {T T₀ J₀ I₀ W V : C} (τ : T ⟶ T₀) [IsFib τ] (δ : T₀ ⟶ J₀) (g₀ : I₀ ⟶ J₀) [IsFib g₀]

/-- The projection of `T ×_{J₀} I₀` to `T₀ ×_{J₀} I₀`. -/
noncomputable def Fp.base : Fp (τ ≫ δ) g₀ ⟶ Fp δ g₀ :=
  Fp.lift (Fp.fst _ _ ≫ τ) (Fp.snd _ _) (by rw [Category.assoc, Fp.w])

omit [IsFib τ] in
@[reassoc (attr := simp)] theorem Fp.base_fst : Fp.base τ δ g₀ ≫ Fp.fst δ g₀ = Fp.fst _ _ ≫ τ :=
  Fp.lift_fst _ _ _

omit [IsFib τ] in
@[reassoc (attr := simp)] theorem Fp.base_snd : Fp.base τ δ g₀ ≫ Fp.snd δ g₀ = Fp.snd _ _ :=
  Fp.lift_snd _ _ _

omit [IsFib τ] in
theorem Fp.isPullback_base : IsPullback (Fp.fst (τ ≫ δ) g₀) (Fp.base τ δ g₀) τ (Fp.fst δ g₀) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => Fp.lift s.fst (s.snd ≫ Fp.snd _ _) ?_) (fun s => by simp) (fun s => ?_)
    fun s m h h' => ?_⟩⟩
  · rw [← Category.assoc, s.condition, Category.assoc, Fp.w, Category.assoc]
  · exact Fp.ext (by simpa using s.condition) (by simp)
  · exact Fp.ext (by simpa using h) (by simp [← h'])

instance : IsFib (Fp.base τ δ g₀) :=
  ⟨PathCategory.fib_pullback (Fp.isPullback_base τ δ g₀).flip IsFib.out⟩

variable {τ δ g₀}

/-- A cell of `T` and a point of `I₀` give a cell of `T ×_{J₀} I₀`. -/
noncomputable def Cell.pair (δ : T₀ ⟶ J₀) (g₀ : I₀ ⟶ J₀) [IsFib g₀] {t t' : W ⟶ T}
    (c : Cell τ t t') {y y' : W ⟶ Fp (τ ≫ δ) g₀} (h : y ≫ Fp.fst _ _ = t)
    (h' : y' ≫ Fp.fst _ _ = t') (hi : y ≫ Fp.snd _ _ = y' ≫ Fp.snd _ _) :
    Cell (Fp.base τ δ g₀) y y' :=
  Cell.pull (Fp.isPullback_base τ δ g₀)
    (Fp.ext (by simp [reassoc_of% h, reassoc_of% h', c.over]) (by simp [hi])) h h' c

omit [IsFib τ] in
theorem Cell.isOver_fst : IsOver (Fp.base τ δ g₀) τ (Fp.fst (τ ≫ δ) g₀) :=
  Cell.isOver_of_isPullback (Fp.isPullback_base τ δ g₀)

theorem Cell.push_pair {t t' : W ⟶ T} (c : Cell τ t t') {y y' : W ⟶ Fp (τ ≫ δ) g₀}
    (h : y ≫ Fp.fst _ _ = t) (h' : y' ≫ Fp.fst _ _ = t') (hi : y ≫ Fp.snd _ _ = y' ≫ Fp.snd _ _) :
    (c.pair δ g₀ h h' hi).push Cell.isOver_fst h h' = c := Cell.push_pull _ _ _ _ _

theorem Cell.pair_ext {t t' : W ⟶ T} {y y' : W ⟶ Fp (τ ≫ δ) g₀}
    (h : y ≫ Fp.fst _ _ = t) (h' : y' ≫ Fp.fst _ _ = t') {c d : Cell (Fp.base τ δ g₀) y y'}
    (e : c.push Cell.isOver_fst h h' = d.push Cell.isOver_fst h h') : c = d :=
  Cell.push_injective (Fp.isPullback_base τ δ g₀) h h' e

theorem Cell.pair_trans {t t' t'' : W ⟶ T} (c : Cell τ t t') (d : Cell τ t' t'')
    {y y' y'' : W ⟶ Fp (τ ≫ δ) g₀} (h : y ≫ Fp.fst _ _ = t) (h' : y' ≫ Fp.fst _ _ = t')
    (h'' : y'' ≫ Fp.fst _ _ = t'') (hi : y ≫ Fp.snd _ _ = y' ≫ Fp.snd _ _)
    (hi' : y' ≫ Fp.snd _ _ = y'' ≫ Fp.snd _ _) :
    (c ◇ d).pair δ g₀ h h'' (hi.trans hi') = c.pair δ g₀ h h' hi ◇ d.pair δ g₀ h' h'' hi' := by
  refine Cell.pair_ext h h'' ?_
  rw [Cell.push_trans _ _ _ _ h', Cell.push_pair, Cell.push_pair, Cell.push_pair]

@[simp] theorem Cell.pair_refl {t : W ⟶ T} {y : W ⟶ Fp (τ ≫ δ) g₀} (h h' : y ≫ Fp.fst _ _ = t)
    (hi : y ≫ Fp.snd _ _ = y ≫ Fp.snd _ _) :
    (Cell.refl τ t).pair δ g₀ h h' hi = Cell.refl _ y := by
  refine Cell.pair_ext h h' ?_
  rw [Cell.push_pair, Cell.push_refl]

theorem Cell.pair_symm {t t' : W ⟶ T} (c : Cell τ t t') {y y' : W ⟶ Fp (τ ≫ δ) g₀}
    (h : y ≫ Fp.fst _ _ = t) (h' : y' ≫ Fp.fst _ _ = t') (hi : y' ≫ Fp.snd _ _ = y ≫ Fp.snd _ _) :
    c.symm.pair δ g₀ h' h hi = (c.pair δ g₀ h h' hi.symm).symm := by
  refine Cell.pair_ext h' h ?_
  rw [Cell.push_symm, Cell.push_pair, Cell.push_pair]

theorem Cell.res_pair (σ : V ⟶ W) {t t' : W ⟶ T} (c : Cell τ t t') {y y' : W ⟶ Fp (τ ≫ δ) g₀}
    (h : y ≫ Fp.fst _ _ = t) (h' : y' ≫ Fp.fst _ _ = t') (hi : y ≫ Fp.snd _ _ = y' ≫ Fp.snd _ _)
    {z z' : V ⟶ Fp (τ ≫ δ) g₀} (l : σ ≫ y = z) (l' : σ ≫ y' = z') :
    (c.pair δ g₀ h h' hi).res σ l l' =
      (c.res σ rfl rfl).pair δ g₀ (by rw [← l, Category.assoc, h])
        (by rw [← l', Category.assoc, h'])
        (by rw [← l, ← l', Category.assoc, hi, Category.assoc]) := by
  refine Cell.pair_ext (by rw [← l, Category.assoc, h]) (by rw [← l', Category.assoc, h']) ?_
  rw [Cell.push_pair]
  have := congrArg (fun c => c.res σ rfl rfl) (Cell.push_pair (δ := δ) (g₀ := g₀) c h h' hi)
  rw [← this, Cell.res_push _ _ _ l l']

end Pair

namespace PiOver

variable {J J₀ I₀ I X W V : C} {j : J ⟶ J₀} {g₀ : I₀ ⟶ J₀} [IsFib g₀] {i₁ : I ⟶ J}
  {i₂ : I ⟶ I₀} {f : X ⟶ I} [IsFib f] (S : PiOver j g₀ i₁ i₂ f)

/-- The value of a point of the Pi-type. -/
noncomputable def app (a : W ⟶ S.E) (i : W ⟶ I₀) (h : a ≫ S.e ≫ j = i ≫ g₀) : W ⟶ X :=
  Fp.lift a i h ≫ S.ev

theorem lift_ev (a : W ⟶ S.E) (i : W ⟶ I₀) (h : a ≫ S.e ≫ j = i ≫ g₀) :
    Fp.lift a i h ≫ S.ev = S.app a i h := rfl

@[reassoc] theorem comp_app (σ : V ⟶ W) (a : W ⟶ S.E) (i : W ⟶ I₀) (h : a ≫ S.e ≫ j = i ≫ g₀) :
    σ ≫ S.app a i h = S.app (σ ≫ a) (σ ≫ i) (by simp only [Category.assoc, h]) := by
  rw [app, app, ← Category.assoc]; congr 1; exact Fp.ext (by simp) (by simp)

theorem app_congr {a a' : W ⟶ S.E} {i i' : W ⟶ I₀} (ha : a = a') (hi : i = i')
    (h : a ≫ S.e ≫ j = i ≫ g₀) : S.app a i h = S.app a' i' (ha ▸ hi ▸ h) := by subst ha hi; rfl

@[reassoc] theorem app₁ (a : W ⟶ S.E) (i : W ⟶ I₀) (h : a ≫ S.e ≫ j = i ≫ g₀) :
    S.app a i h ≫ f ≫ i₁ = a ≫ S.e := by rw [app, Category.assoc, S.ev₁]; simp

@[reassoc] theorem app₂ (a : W ⟶ S.E) (i : W ⟶ I₀) (h : a ≫ S.e ≫ j = i ≫ g₀) :
    S.app a i h ≫ f ≫ i₂ = i := by rw [app, Category.assoc, S.ev₂]; simp

theorem app_over (sq : IsPullback i₁ i₂ j g₀) (a : W ⟶ S.E) (i : W ⟶ I₀)
    (h : a ≫ S.e ≫ j = i ≫ g₀) :
    S.app a i h ≫ f = sq.lift (a ≫ S.e) i (by rw [Category.assoc, h]) :=
  sq.hom_ext (by rw [Category.assoc, app₁]; simp) (by rw [Category.assoc, app₂]; simp)

/-- **Every family comes from a point of the Pi-type.** -/
theorem exists_app {T : C} (d : T ⟶ J) {δ : T ⟶ J₀} (hδ : d ≫ j = δ) (x : Fp δ g₀ ⟶ X)
    (h₁ : x ≫ f ≫ i₁ = Fp.fst _ _ ≫ d) (h₂ : x ≫ f ≫ i₂ = Fp.snd _ _) :
    ∃ (a : T ⟶ S.E) (h : a ≫ S.e = d), Nonempty (Cell f (S.app (Fp.fst δ g₀ ≫ a) (Fp.snd δ g₀)
      (by rw [Category.assoc, reassoc_of% h, hδ, Fp.w])) x) := by
  obtain ⟨a, h, k⟩ := S.exists_lam d hδ x h₁ h₂; exact ⟨a, h, k.cell⟩

/-- **Points with homotopic values are homotopic.** -/
theorem exists_cell {T : C} {a a' : T ⟶ S.E} {δ : T ⟶ J₀} (h : a ≫ S.e ≫ j = δ)
    (l : a ≫ S.e = a' ≫ S.e)
    (c : Cell f (S.app (Fp.fst δ g₀ ≫ a) (Fp.snd δ g₀) (by rw [Category.assoc, h, Fp.w]))
      (S.app (Fp.fst δ g₀ ≫ a') (Fp.snd δ g₀)
        (by rw [Category.assoc, ← Category.assoc a', ← l, Category.assoc, h, Fp.w]))) :
    Nonempty (Cell S.e a a') :=
  (S.ext a a' h (by rw [← Category.assoc, ← l, Category.assoc, h]) l c.ho).cell

theorem isOver_ev (sq : IsPullback i₁ i₂ j g₀) : IsOver (Fp.base S.e j g₀) f S.ev :=
  ⟨sq.lift (Fp.fst _ _) (Fp.snd _ _) (Fp.w _ _), sq.hom_ext
    (by rw [Category.assoc, S.ev₁]; simp) (by rw [Category.assoc, S.ev₂]; simp)⟩

/-- The value of a cell of the Pi-type. -/
noncomputable def appCell (sq : IsPullback i₁ i₂ j g₀) {a a' : W ⟶ S.E} (c : Cell S.e a a')
    (i : W ⟶ I₀) (h : a ≫ S.e ≫ j = i ≫ g₀) (h' : a' ≫ S.e ≫ j = i ≫ g₀) :
    Cell f (S.app a i h) (S.app a' i h') :=
  (c.pair j g₀ (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) (by simp)).push (S.isOver_ev sq)
    (S.lift_ev a i h) (S.lift_ev a' i h')

variable (sq : IsPullback i₁ i₂ j g₀)

theorem appCell_trans {a a' a'' : W ⟶ S.E} (c : Cell S.e a a') (d : Cell S.e a' a'') (i : W ⟶ I₀)
    (h h' h'') : S.appCell sq (c ◇ d) i h h'' =
      S.appCell sq c i h h' ◇ S.appCell sq d i h' h'' := by
  rw [appCell, Cell.pair_trans _ _ _ (Fp.lift_fst _ _ h') _ (by simp) (by simp),
    Cell.push_trans _ _ _ _ (S.lift_ev a' i h')]; rfl

@[simp] theorem appCell_refl (a : W ⟶ S.E) (i : W ⟶ I₀) (h h') :
    S.appCell sq (Cell.refl S.e a) i h h' = Cell.refl f _ := by
  rw [appCell, Cell.pair_refl, Cell.push_refl]

theorem appCell_symm {a a' : W ⟶ S.E} (c : Cell S.e a a') (i : W ⟶ I₀) (h h') :
    S.appCell sq c.symm i h' h = (S.appCell sq c i h h').symm := by
  rw [appCell, Cell.pair_symm, Cell.push_symm]; rfl

theorem res_appCell (σ : V ⟶ W) {a a' : W ⟶ S.E} (c : Cell S.e a a') (i : W ⟶ I₀) (h h')
    {b b' : V ⟶ S.E} (l : σ ≫ a = b) (l' : σ ≫ a' = b') {i' : V ⟶ I₀} (hi : σ ≫ i = i')
    (k : σ ≫ S.app a i h = S.app b i' (by rw [← l, ← hi, Category.assoc, h, Category.assoc]))
    (k' : σ ≫ S.app a' i h' = S.app b' i'
      (by rw [← l', ← hi, Category.assoc, h', Category.assoc])) :
    (S.appCell sq c i h h').res σ k k' = S.appCell sq (c.res σ l l') i' _ _ := by
  subst l l' hi
  rw [appCell, appCell, Cell.res_push _ _ _ (w := Fp.lift (σ ≫ a) (σ ≫ i) (by simp [h]))
    (w' := Fp.lift (σ ≫ a') (σ ≫ i) (by simp [h'])) (Fp.ext (by simp) (by simp))
    (Fp.ext (by simp) (by simp)), Cell.res_pair]

/-- **The action of `t ↦ v t · i t` on a cell**, when `i` only depends on the base point. -/
theorem push_app {T T₀ : C} {τ : T ⟶ T₀} [IsFib τ] {v : T ⟶ S.E} {i : T ⟶ I₀} (h)
    {u : T₀ ⟶ J} (hu : v ≫ S.e = τ ≫ u) {i₀ : T₀ ⟶ I₀} (hi : i = τ ≫ i₀) (w : u ≫ j = i₀ ≫ g₀)
    (hv : IsOver τ S.e v) (hk : IsOver τ f (S.app v i h)) {t t' : W ⟶ T} (σ : Cell τ t t')
    {b b' : W ⟶ S.E} (hb : t ≫ v = b) (hb' : t' ≫ v = b') {m : W ⟶ I₀} (l l')
    (n : t ≫ S.app v i h = S.app b m l) (n' : t' ≫ S.app v i h = S.app b' m l') (r : t ≫ i = m) :
    σ.push hk n n' = S.appCell sq (σ.push hv hb hb') m l l' := by
  subst hb hb'
  have r' : t' ≫ i = m := by rw [← r, hi, ← Category.assoc, ← Category.assoc, σ.over]
  let κ : T ⟶ Fp (S.e ≫ j) g₀ := Fp.lift v i h
  have hκ : IsOver τ (Fp.base S.e j g₀) κ :=
    ⟨Fp.lift u i₀ w, Fp.ext (by simp [κ, hu]) (by simp [κ, hi])⟩
  have e₁ : t ≫ κ = Fp.lift (t ≫ v) m l := Fp.ext (by simp [κ]) (by simpa [κ] using r)
  have e₂ : t' ≫ κ = Fp.lift (t' ≫ v) m l' := Fp.ext (by simp [κ]) (by simpa [κ] using r')
  refine (Cell.push_push hκ (S.isOver_ev sq) _ e₁ e₂ (S.lift_ev _ _ _)
    (S.lift_ev _ _ _) hk).symm.trans ?_
  rw [appCell]
  congr 1
  refine Cell.pair_ext (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) ?_
  have o : κ ≫ Fp.fst _ _ = v := Fp.lift_fst _ _ _
  rw [Cell.push_pair, Cell.push_push _ _ _ _ _ _ _ (o ▸ hv)]
  congr 1

/-- **The comparison of a family with its point is natural.** -/
theorem natural {T T₀ : C} {τ : T ⟶ T₀} [IsFib τ] {δ : T₀ ⟶ J₀} (d : T₀ ⟶ J) (hd : d ≫ j = δ)
    {a : T ⟶ S.E} (ha : a ≫ S.e = τ ≫ d) (hk : IsOver τ S.e a) {x : Fp (τ ≫ δ) g₀ ⟶ X}
    (hx : IsOver (Fp.base τ δ g₀) f x) (l)
    (β : Cell f (S.app (Fp.fst (τ ≫ δ) g₀ ≫ a) (Fp.snd _ _) l) x) {t t' : W ⟶ T} (σ : Cell τ t t')
    {b b' : W ⟶ S.E} (hb : t ≫ a = b) (hb' : t' ≫ a = b') {i : W ⟶ I₀}
    (h : t ≫ τ ≫ δ = i ≫ g₀) (h' : t' ≫ τ ≫ δ = i ≫ g₀) (m m')
    {y y' : W ⟶ X} (hy : Fp.lift t i h ≫ x = y) (hy' : Fp.lift t' i h' ≫ x = y') (n n') :
    S.appCell sq (σ.push hk hb hb') i m m' ◇ β.res (Fp.lift t' i h') n' hy' =
      β.res (Fp.lift t i h) n hy ◇ (σ.pair δ g₀ (Fp.lift_fst t i h) (Fp.lift_fst t' i h')
        (by simp)).push hx hy hy' := by
  subst hb hb' hy hy'
  have hv : IsOver (Fp.base τ δ g₀) S.e (Fp.fst (τ ≫ δ) g₀ ≫ a) :=
    ⟨Fp.fst _ _ ≫ d, by simp [ha]⟩
  have hκ : IsOver (Fp.base τ δ g₀) f (S.app (Fp.fst (τ ≫ δ) g₀ ≫ a) (Fp.snd _ _) l) := by
    obtain ⟨w, hw⟩ := S.isOver_ev sq
    refine ⟨Fp.lift (Fp.fst _ _ ≫ d) (Fp.snd _ _) (by rw [Category.assoc, hd, Fp.w]) ≫ w, ?_⟩
    rw [app, Category.assoc, hw, ← Category.assoc, ← Category.assoc]
    congr 1; exact Fp.ext (by simp [ha]) (by simp)
  have key : S.appCell sq (σ.push hk rfl rfl) i m m' =
      (σ.pair δ g₀ (Fp.lift_fst t i h) (Fp.lift_fst t' i h') (by simp)).push hκ n n' := by
    rw [S.push_app sq l (u := Fp.fst _ _ ≫ d) (by simp [ha]) (Fp.base_snd τ δ g₀).symm
      (by rw [Category.assoc, hd, Fp.w]) hv hκ _ (by simp) (by simp) m m' n n' (by simp)]
    congr 1
    refine Eq.trans ?_ (Cell.push_push Cell.isOver_fst hk _ (Fp.lift_fst t i h)
      (Fp.lift_fst t' i h') rfl rfl hv)
    rw [Cell.push_pair]
  rw [key]
  exact Cell.naturality hκ hx β _ _ _ _ _

end PiOver

end ComputationalPaths.PathCategories
