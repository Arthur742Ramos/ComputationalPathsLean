/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.OrdinaryPiStrong
import ComputationalPaths.Path.TypeTheory.TorsionHomotopies
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# The path category of small groupoids

Small groupoids, isofibrations and equivalences form a path category (`Grpd`), the groupoid model of
Hofmann and Streicher.  `SmallGroupoid.hasPi` proves that it has an ordinary homotopy Pi-type for
every two composable fibrations.  So it is an example for `IsPi.isStrongPi`, and all its homotopy
Pi-types are strong (`SmallGroupoid.sections_isStrongPi`).

The Pi-type of `f : X ⥤ I` and `g : I ⥤ J` is the usual groupoid of sections.  The fibre of `g` over
`j` is the comma category of the `i` with an arrow `g i ⟶ j`, so that each arrow of `J` acts on
these fibres without a choice of lifts.

* `Sections f g`: the objects are the pairs of an object `j` and a section of `f` over the fibre at
  `j`.  An arrow is an arrow of `J` and a compatible family of vertical arrows of `X`.
* `Sections.eval`, `Sections.lam`: evaluation, and the map to `Sections f g` that a family gives.
* `Sections.exists_vertical_of_evalAll`: two maps to `Sections f g` with isomorphic values are
  isomorphic, over `J`.
* `pairing_isEquivalence`: if `g` is an isofibration, the pullback of `g` is equivalent to the comma
  category.  So the values on the pullback determine those on the comma category.

Homotopies over a base are natural transformations that the base sends to identities (`Vertical`,
`SmallGroupoid.ho_iff`).
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-! ## Vertical transformations -/

section Vertical

variable {K : Type u₁} {Y : Type u₂} {Z : Type u₃} [Category.{v₁} K] [Groupoid.{v₂} Y]
  [Groupoid.{v₃} Z] (p : Y ⥤ Z)

/-- A transformation is *vertical* for `p` if `p` sends it to identities. -/
def Vertical {F G : K ⥤ Y} (ζ : F ⟶ G) : Prop :=
  ∀ k, ∃ e : p.obj (F.obj k) = p.obj (G.obj k), p.map (ζ.app k) = eqToHom e

/-- The arrows that `p` sends to identities. -/
abbrev VerticalArrow : Type _ :=
  ObjectProperty.FullSubcategory fun k : Arrow Y =>
    ∃ e : p.obj k.left = p.obj k.right, p.map k.hom = eqToHom e

namespace VerticalArrow

/-- The start of a vertical arrow. -/
abbrev s : VerticalArrow p ⥤ Y := ObjectProperty.ι _ ⋙ Arrow.leftFunc

/-- The end of a vertical arrow. -/
abbrev t : VerticalArrow p ⥤ Y := ObjectProperty.ι _ ⋙ Arrow.rightFunc

/-- The functor to vertical arrows that a vertical transformation gives. -/
def ofNatTrans {F G : K ⥤ Y} (ζ : F ⟶ G) (h : Vertical p ζ) : K ⥤ VerticalArrow p :=
  ObjectProperty.lift _ (arrowFunctor ζ) h

/-- The identity arrows. -/
def r : Y ⥤ VerticalArrow p := ofNatTrans p (𝟙 (𝟭 Y)) fun y => ⟨rfl, p.map_id y⟩

theorem over : s p ⋙ p = t p ⋙ p :=
  CategoryTheory.Functor.ext (fun k => k.2.choose) fun k l f => by
    have h := congrArg p.map (Arrow.w f.hom)
    rw [p.map_comp, p.map_comp, k.2.choose_spec, l.2.choose_spec] at h
    exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.assoc _ _ _)

noncomputable instance : Groupoid (VerticalArrow p) :=
  haveI (k l : Arrow Y) (f : k ⟶ l) : IsIso f := Arrow.isIso_of_isIso_left_of_isIso_right f
  .ofIsIso fun f => by
    have : IsIso ((ObjectProperty.ι _).map f) := this _ _ _
    exact isIso_of_fully_faithful (ObjectProperty.ι _) f

theorem r_isEquivalence : (r p).IsEquivalence where
  faithful := ⟨fun {x y f g} e =>
    congrArg (fun k : (r p).obj x ⟶ (r p).obj y => k.hom.left) e⟩
  full := ⟨fun {x y} f => ⟨f.hom.left, by
    refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl ?_)
    have := Arrow.w f.hom
    exact (Category.comp_id _).symm.trans (this.trans (Category.id_comp _))⟩⟩
  essSurj := ⟨fun k => ⟨k.obj.left, by
    let u : k.obj.left ⟶ k.obj.right := k.obj.hom
    let f : (r p).obj k.obj.left ⟶ k := ObjectProperty.homMk (Arrow.homMk (𝟙 _) u
      ((Category.id_comp _).trans (Category.id_comp _).symm))
    exact ⟨asIso f⟩⟩⟩

end VerticalArrow

variable {p}

/-- Between the start and the end of the paths over a base there is a vertical transformation. -/
theorem exists_vertical {P : Type u₄} [Groupoid.{v₄} P] {r : Y ⥤ P} {s t : P ⥤ Y}
    (hr : r.IsEquivalence) (hs : r ⋙ s = 𝟭 Y) (ht : r ⋙ t = 𝟭 Y) (h : s ⋙ p = t ⋙ p) :
    ∃ θ : s ⟶ t, Vertical p θ := by
  obtain ⟨θ, hθ⟩ := exists_line r s t hr hs ht
  refine ⟨θ, fun k => ⟨congrArg (fun F : P ⥤ Z => F.obj k) h, ?_⟩⟩
  have : Functor.whiskerRight θ p = eqToHom h := natTrans_eq r fun y => by
    rw [Functor.whiskerRight_app, hθ, eqToHom_map, eqToHom_app]
  have := congrArg (fun η : s ⋙ p ⟶ t ⋙ p => η.app k) this
  exact this.trans (eqToHom_app _ _)

theorem Vertical.whiskerLeft {F G : K ⥤ Y} {ζ : F ⟶ G} (h : Vertical p ζ) {L : Type*} [Category L]
    (H : L ⥤ K) : Vertical p (Functor.whiskerLeft H ζ) := fun l => h (H.obj l)

end Vertical

/-! ## Dependent products -/

section Products

variable {X : Type u₁} {I : Type u₂} {J : Type u₃} [Groupoid.{v₁} X] [Groupoid.{v₂} I]
  [Groupoid.{v₃} J] (f : X ⥤ I) (g : I ⥤ J)

/-- The dependent product: its objects over `j` are the sections of `X` over the objects of `I`
with an arrow to `j`. -/
structure Sections where
  /-- The object of the base. -/
  base : J
  /-- The section. -/
  sec : CostructuredArrow g base ⥤ X
  over : sec ⋙ f = CostructuredArrow.proj g base

variable {f g}

namespace Sections

theorem obj_over (s : Sections f g) (c : CostructuredArrow g s.base) :
    f.obj (s.sec.obj c) = c.left := congrArg (fun F => F.obj c) s.over

theorem map_over (s : Sections f g) {c c' : CostructuredArrow g s.base} (h : c ⟶ c') :
    f.map (s.sec.map h) = eqToHom (s.obj_over c) ≫ h.left ≫ eqToHom (s.obj_over c').symm :=
  Functor.congr_hom s.over h

/-- An arrow of sections over `base`: a value at each arrow of `I` over `base`. -/
@[ext (iff := false)] structure Hom (s s' : Sections f g) where
  /-- The arrow of the base. -/
  base : s.base ⟶ s'.base
  /-- The values. -/
  app (c : CostructuredArrow g s.base) (c' : CostructuredArrow g s'.base) (k : c.left ⟶ c'.left)
    (w : g.map k ≫ c'.hom = c.hom ≫ base) : s.sec.obj c ⟶ s'.sec.obj c'
  over c c' k w : f.map (app c c' k w) =
    eqToHom (s.obj_over c) ≫ k ≫ eqToHom (s'.obj_over c').symm
  left {b c : CostructuredArrow g s.base} (h : b ⟶ c) (c' : CostructuredArrow g s'.base)
    (k : c.left ⟶ c'.left) (w : g.map k ≫ c'.hom = c.hom ≫ base)
    (w' : g.map (h.left ≫ k) ≫ c'.hom = b.hom ≫ base) :
    app b c' (h.left ≫ k) w' = s.sec.map h ≫ app c c' k w
  right (c : CostructuredArrow g s.base) {b c' : CostructuredArrow g s'.base} (h : b ⟶ c')
    (k : c.left ⟶ b.left) (w : g.map k ≫ b.hom = c.hom ≫ base)
    (w' : g.map (k ≫ h.left) ≫ c'.hom = c.hom ≫ base) :
    app c c' (k ≫ h.left) w' = app c b k w ≫ s'.sec.map h

variable {s s' s'' : Sections f g}

theorem Hom.ext' {α β : Hom s s'} (h : α.base = β.base)
    (h' : ∀ c c' k w w', α.app c c' k w = β.app c c' k w') : α = β := by
  obtain ⟨a, α, _, _, _⟩ := α
  obtain ⟨b, β, _, _, _⟩ := β
  obtain rfl : a = b := h
  congr
  funext c c' k w; exact h' c c' k w w

theorem Hom.left' (α : Hom s s') {b c : CostructuredArrow g s.base} (h : b ⟶ c)
    (c' : CostructuredArrow g s'.base) (k : c.left ⟶ c'.left) {k' : b.left ⟶ c'.left}
    (e : h.left ≫ k = k') (w w') : α.app b c' k' w' = s.sec.map h ≫ α.app c c' k w := by
  subst e; exact α.left h c' k w w'

theorem Hom.right' (α : Hom s s') (c : CostructuredArrow g s.base)
    {b c' : CostructuredArrow g s'.base} (h : b ⟶ c') (k : c.left ⟶ b.left)
    {k' : c.left ⟶ c'.left} (e : k ≫ h.left = k') (w w') :
    α.app c c' k' w' = α.app c b k w ≫ s'.sec.map h := by
  subst e; exact α.right c h k w w'

/-- The value at a composite does not depend on the object in the middle. -/
theorem Hom.app_comp (α : Hom s s') (β : Hom s' s'') {c : CostructuredArrow g s.base}
    {b b' : CostructuredArrow g s'.base} {c' : CostructuredArrow g s''.base}
    (k : c.left ⟶ b.left) (l : b.left ⟶ c'.left) (k' : c.left ⟶ b'.left) (l' : b'.left ⟶ c'.left)
    (e : k ≫ l = k' ≫ l') (w₁ w₂ w₁' w₂') :
    α.app c b k w₁ ≫ β.app b c' l w₂ = α.app c b' k' w₁' ≫ β.app b' c' l' w₂' := by
  let h : b ⟶ b' := CostructuredArrow.homMk (Groupoid.inv k ≫ k') (by
    rw [g.map_comp, Category.assoc, w₁', ← w₁, ← Category.assoc, ← g.map_comp]; simp)
  have hk : k ≫ h.left = k' := by simp [h]
  have hl : h.left ≫ l' = l := by simp [h, ← e]
  have e₁ := α.right c h k w₁ (by rw [hk]; exact w₁')
  have e₂ := β.left h c' l' w₂' (by rw [hl]; exact w₂)
  simp only [hk, hl] at e₁ e₂
  rw [e₁, e₂, Category.assoc]

/-- The end of an arrow over `u`. -/
abbrev push (c : CostructuredArrow g s.base) (u : s.base ⟶ s'.base) :
    CostructuredArrow g s'.base := CostructuredArrow.mk (c.hom ≫ u)

/-- The composite of two arrows of sections. -/
def Hom.comp (α : Hom s s') (β : Hom s' s'') : Hom s s'' where
  base := α.base ≫ β.base
  app c c' k w := α.app c (push c α.base) (𝟙 _) (by simp) ≫
    β.app (push c α.base) c' k (by simpa using w)
  over c c' k w := by
    refine (f.map_comp _ _).trans ?_
    rw [α.over, β.over]; simp
  left {b c} h c' k w w' := by
    have := α.left h (push c α.base) (𝟙 _) (by simp) (by simp)
    refine Eq.trans ?_ ((congrArg (· ≫ β.app _ c' k _) this).trans (Category.assoc _ _ _))
    exact Hom.app_comp α β _ _ _ _ (by simp) _ _ _ _
  right c b c' h k w w' := by
    rw [Category.assoc, ← β.right (push c α.base) h k (by simpa using w) (by simpa using w')]

theorem Hom.comp_app (α : Hom s s') (β : Hom s' s'') {c : CostructuredArrow g s.base}
    (b : CostructuredArrow g s'.base) {c' : CostructuredArrow g s''.base}
    (k : c.left ⟶ b.left) (l : b.left ⟶ c'.left) (m : c.left ⟶ c'.left) (e : k ≫ l = m) (w w₁ w₂) :
    (α.comp β).app c c' m w = α.app c b k w₁ ≫ β.app b c' l w₂ :=
  Hom.app_comp α β _ _ _ _ (by simp [e]) _ _ _ _

/-- The identity of a section. -/
def Hom.id (s : Sections f g) : Hom s s where
  base := 𝟙 _
  app c c' k w := s.sec.map (CostructuredArrow.homMk k (by simpa using w))
  over c c' k w := s.map_over _
  left h c' k w w' := by rw [← s.sec.map_comp]; congr 1
  right c b c' h k w w' := by rw [← s.sec.map_comp]; congr 1

theorem inv_app_cond {u : s.base ⟶ s'.base} {c : CostructuredArrow g s'.base}
    {c' : CostructuredArrow g s.base} {k : c.left ⟶ c'.left}
    (w : g.map k ≫ c'.hom = c.hom ≫ Groupoid.inv u) :
    g.map (Groupoid.inv k) ≫ c.hom = c'.hom ≫ u := by
  rw [← cancel_mono (Groupoid.inv u), Category.assoc, ← w, ← Category.assoc, ← g.map_comp]
  simp

/-- The inverse of an arrow of sections. -/
noncomputable def Hom.inv (α : Hom s s') : Hom s' s where
  base := Groupoid.inv α.base
  app c c' k w := Groupoid.inv (α.app c' c (Groupoid.inv k) (inv_app_cond w))
  over c c' k w := by
    have h := α.over c' c (Groupoid.inv k) (inv_app_cond w)
    generalize α.app c' c (Groupoid.inv k) (inv_app_cond w) = a at h
    rw [Groupoid.inv_eq_inv, Functor.map_inv, IsIso.inv_eq_of_hom_inv_id]
    rw [h]; simp
  left {b c} h c' k w w' := by
    have := α.right c' h (Groupoid.inv (h.left ≫ k)) (inv_app_cond w') (by
      simpa [Groupoid.inv_eq_inv] using inv_app_cond w)
    have e : Groupoid.inv (h.left ≫ k) ≫ h.left = Groupoid.inv k := by simp [Groupoid.inv_eq_inv]
    simp only [e] at this
    rw [this]; simp [Groupoid.inv_eq_inv]
  right c b c' h k w w' := by
    have := α.left h c (Groupoid.inv (k ≫ h.left)) (inv_app_cond w') (by
      simpa [Groupoid.inv_eq_inv] using inv_app_cond w)
    have e : h.left ≫ Groupoid.inv (k ≫ h.left) = Groupoid.inv k := by simp [Groupoid.inv_eq_inv]
    simp only [e] at this
    rw [this]; simp [Groupoid.inv_eq_inv]

theorem Hom.id_comp (α : Hom s s') : (Hom.id s).comp α = α :=
  Hom.ext' (Category.id_comp _) fun c c' k w w' => by
    refine (Hom.comp_app _ α c (𝟙 _) k k (by simp) w (by simp [Hom.id]) w').trans ?_
    exact (congrArg (· ≫ α.app c c' k w') (s.sec.map_id c)).trans (Category.id_comp _)

theorem Hom.comp_id (α : Hom s s') : α.comp (Hom.id s') = α :=
  Hom.ext' (Category.comp_id _) fun c c' k w w' => by
    refine (Hom.comp_app α _ c' k (𝟙 _) k (by simp) w w' (by simp [Hom.id])).trans ?_
    exact (congrArg (α.app c c' k w' ≫ ·) (s'.sec.map_id c')).trans (Category.comp_id _)

theorem Hom.assoc {s₃ : Sections f g} (α : Hom s s') (β : Hom s' s'') (γ : Hom s'' s₃) :
    (α.comp β).comp γ = α.comp (β.comp γ) :=
  Hom.ext' (Category.assoc _ _ _) fun c c' k w w' => by
    let b : CostructuredArrow g s'.base := push c α.base
    let b' : CostructuredArrow g s''.base := push b β.base
    have h₁ : g.map (𝟙 c.left) ≫ b.hom = c.hom ≫ α.base := by simp [b]
    have h₂ : g.map (𝟙 c.left) ≫ b'.hom = b.hom ≫ β.base := by simp [b', b]
    have h₃ : g.map k ≫ c'.hom = b'.hom ≫ γ.base := by
      simpa [b', b, Hom.comp] using w
    have h₄ : g.map (𝟙 c.left) ≫ b'.hom = c.hom ≫ (α.comp β).base := by simp [b', b, Hom.comp]
    have h₅ : g.map k ≫ c'.hom = b.hom ≫ (β.comp γ).base := by simpa [b, Hom.comp] using w
    refine (Hom.comp_app (α.comp β) γ b' (𝟙 _) k k (by simp) w h₄ h₃).trans (.trans ?_
      (Hom.comp_app α (β.comp γ) b (𝟙 _) k k (by simp) w' h₁ h₅).symm)
    refine (congrArg (· ≫ γ.app b' c' k h₃) (Hom.comp_app α β b (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
      h₄ h₁ h₂)).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (α.app c b (𝟙 _) h₁ ≫ ·)
      (Hom.comp_app β γ b' (𝟙 _) k k (by simp) h₅ h₂ h₃).symm

theorem Hom.inv_comp (α : Hom s s') : α.inv.comp α = Hom.id s' :=
  Hom.ext' (Groupoid.inv_comp _) fun c c' k w w' => by
    let b : CostructuredArrow g s.base := push c (Groupoid.inv α.base)
    have h₁ : g.map (𝟙 c.left) ≫ b.hom = c.hom ≫ α.inv.base := by simp [b, Hom.inv]
    have h₂ : g.map k ≫ c'.hom = b.hom ≫ α.base := by
      have : g.map k ≫ c'.hom = c.hom := by simpa [Hom.id] using w'
      simp [b, this]
    have h₃ := inv_app_cond (s := s) (s' := s') (u := α.base) (c := c) (c' := b) h₁
    have e : Groupoid.inv (𝟙 c.left) ≫ k = k := by simp [Groupoid.inv_eq_inv]
    rw [Hom.comp_app α.inv α b (𝟙 _) k k (by simp) w h₁ h₂]
    have := α.right b (CostructuredArrow.homMk k (by simpa [Hom.id] using w') : c ⟶ c')
      (Groupoid.inv (𝟙 _)) h₃ ((congrArg (fun k => g.map k ≫ c'.hom) e).trans h₂)
    simp only [CostructuredArrow.homMk_left, e] at this
    rw [this]
    simp [Hom.inv, Hom.id]

noncomputable instance : Groupoid (Sections f g) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  inv := Hom.inv
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  inv_comp := Hom.inv_comp
  comp_inv α := by
    have e : α.inv.inv = α := calc
      α.inv.inv = α.inv.inv.comp (α.inv.comp α) := by rw [Hom.inv_comp, Hom.comp_id]
      _ = α := by rw [← Hom.assoc, Hom.inv_comp, Hom.id_comp]
    exact (congrArg (·.comp α.inv) e).symm.trans (Hom.inv_comp α.inv)

/-- The projection to the base. -/
def proj : Sections f g ⥤ J where
  obj s := s.base
  map α := Hom.base α

/-- The projection is an isofibration. -/
theorem isoFib_proj : IsoFib (proj (f := f) (g := g)) := fun s j u => by
  let u : s.base ⟶ j := u
  let φ := CostructuredArrow.map (S := g) (Groupoid.inv u)
  let s' : Sections f g := ⟨j, φ ⋙ s.sec, by rw [Functor.assoc, s.over]; rfl⟩
  have cond : ∀ {c : CostructuredArrow g s.base} {c' : CostructuredArrow g j}
      {k : c.left ⟶ c'.left}, g.map k ≫ c'.hom = c.hom ≫ u →
        g.map k ≫ (φ.obj c').hom = c.hom := fun {c c' k} w => by
    change g.map k ≫ c'.hom ≫ Groupoid.inv u = _
    rw [← Category.assoc, w]; simp [Groupoid.inv_eq_inv]
  let α : Hom s s' :=
    { base := u
      app := fun c c' k w => s.sec.map (CostructuredArrow.homMk k (cond w) : c ⟶ φ.obj c')
      over := fun c c' k w => s.map_over _
      left := fun h c' k w w' => by rw [← s.sec.map_comp]; congr 1
      right := fun c b c' h k w w' => by
        change _ = _ ≫ s.sec.map (φ.map h)
        rw [← s.sec.map_comp]; congr 1 }
  exact ⟨s', α, rfl⟩

/-! ### Evaluation -/

variable {K : Type u₄} [Category.{v₄} K]

/-- The value of a family of sections at a family of objects over the base. -/
def eval (A : K ⥤ Sections f g) (B : K ⥤ I) (v : B ⋙ g ⟶ A ⋙ proj) : K ⥤ X where
  obj k := (A.obj k).sec.obj (CostructuredArrow.mk (v.app k))
  map {k l} m := Hom.app (A.map m) (CostructuredArrow.mk (v.app k))
    (CostructuredArrow.mk (v.app l)) (B.map m) (v.naturality m)
  map_id k := by
    have h := A.map_id k
    have : ∀ (α : A.obj k ⟶ A.obj k) (m : B.obj k ⟶ B.obj k) (w), α = 𝟙 _ → m = 𝟙 _ →
        Hom.app α (CostructuredArrow.mk (v.app k)) (CostructuredArrow.mk (v.app k)) m w = 𝟙 _ := by
      rintro _ _ w rfl rfl
      exact (A.obj k).sec.map_id _
    exact this _ _ _ h (B.map_id k)
  map_comp {k l m} p q := by
    have : ∀ (α : A.obj k ⟶ A.obj m) (n : B.obj k ⟶ B.obj m) (w), α = A.map p ≫ A.map q →
        n = B.map p ≫ B.map q →
        Hom.app α (CostructuredArrow.mk (v.app k)) (CostructuredArrow.mk (v.app m)) n w =
          Hom.app (A.map p) (CostructuredArrow.mk (v.app k)) (CostructuredArrow.mk (v.app l))
            (B.map p) (v.naturality p) ≫ Hom.app (A.map q) (CostructuredArrow.mk (v.app l))
              (CostructuredArrow.mk (v.app m)) (B.map q) (v.naturality q) := by
      rintro _ _ w rfl rfl
      exact Hom.comp_app (A.map p) (A.map q) (c := CostructuredArrow.mk (v.app k))
        (CostructuredArrow.mk (v.app l)) (c' := CostructuredArrow.mk (v.app m)) (B.map p) (B.map q)
        (B.map p ≫ B.map q) rfl w (v.naturality p) (v.naturality q)
    exact this _ _ _ (A.map_comp p q) (B.map_comp p q)

theorem eval_over (A : K ⥤ Sections f g) (B : K ⥤ I) (v : B ⋙ g ⟶ A ⋙ proj) :
    eval A B v ⋙ f = B :=
  CategoryTheory.Functor.ext (fun k => (A.obj k).obj_over _) fun _ _ _ => Hom.over _ _ _ _ _

/-! ### Abstraction -/

section Lam

variable (d : K ⥤ J) (H : Comma g d ⥤ X) (hH : H ⋙ f = Comma.fst g d)

omit [Groupoid X] [Groupoid I] [Groupoid J] in
/-- A functor on a comma category at a composite, given by its two components. -/
theorem _root_.CategoryTheory.Comma.map_eq_comp {X I J : Type*} [Category X] [Category I]
    [Category J] {g : I ⥤ J} {d : K ⥤ J} (H : Comma g d ⥤ X) {x y z : Comma g d} (φ : x ⟶ z)
    (a : x ⟶ y) (b : y ⟶ z) (e : φ.left = a.left ≫ b.left) (e' : φ.right = a.right ≫ b.right) :
    H.map φ = H.map a ≫ H.map b :=
  (congrArg H.map (Comma.hom_ext φ (a ≫ b) e e')).trans (H.map_comp a b)

/-- The objects over `d k`, as objects over `d`. -/
def fibre (k : K) : CostructuredArrow g (d.obj k) ⥤ Comma g d where
  obj c := ⟨c.left, k, c.hom⟩
  map h := ⟨h.left, 𝟙 k, by simp⟩
  map_id c := rfl
  map_comp h h' := Comma.hom_ext _ _ rfl (Category.comp_id _).symm

/-- The family of sections that a section over `d` gives. -/
def lam : K ⥤ Sections f g where
  obj k := ⟨d.obj k, fibre d k ⋙ H, by rw [Functor.assoc, hH]; rfl⟩
  map {k l} m :=
    { base := d.map m
      app := fun c c' n w => H.map (X := ⟨c.left, k, c.hom⟩) (Y := ⟨c'.left, l, c'.hom⟩) ⟨n, m, w⟩
      over := fun c c' n w => Functor.congr_hom hH _
      left := fun h c' n w w' => Comma.map_eq_comp H _ ((fibre d k).map h) _ rfl
        (Category.id_comp _).symm
      right := fun c b c' h n w w' => Comma.map_eq_comp H _ _ ((fibre d l).map h) rfl
        (Category.comp_id _).symm }
  map_id k := Hom.ext' (d.map_id k) fun c c' n w w' => rfl
  map_comp p q := Hom.ext' (d.map_comp p q) fun c c' n w w' => by
    let c₁ : Comma g d := ⟨c.left, _, c.hom ≫ d.map p⟩
    have w₁ : g.map (𝟙 c.left) ≫ c₁.hom = c.hom ≫ d.map p := by simp [c₁]
    have w₂ : g.map n ≫ c'.hom = c₁.hom ≫ d.map q := by simpa [c₁] using w
    exact Comma.map_eq_comp H _ (⟨𝟙 _, p, w₁⟩ : (fibre d _).obj c ⟶ c₁)
      (⟨n, q, w₂⟩ : c₁ ⟶ (fibre d _).obj c') (Category.id_comp _).symm rfl

theorem lam_proj : lam (d := d) (H := H) hH ⋙ proj = d := rfl

end Lam

/-! ### Extensionality -/

/-- The value at all objects over the base. -/
noncomputable def evalAll {d : K ⥤ J} (A : K ⥤ Sections f g) (h : A ⋙ proj = d) : Comma g d ⥤ X :=
  eval (Comma.snd g d ⋙ A) (Comma.fst g d)
    (Comma.natTrans g d ≫ Functor.whiskerLeft (Comma.snd g d) (eqToHom h.symm))

section Ext

variable {A B : K ⥤ Sections f g} (h : B ⋙ proj = A ⋙ proj)

/-- The equality of the bases, as an arrow. -/
def baseEq (t : K) : (A.obj t).base ⟶ (B.obj t).base :=
  eqToHom (congrArg (fun F : K ⥤ J => F.obj t) h).symm

/-- An object over the base of `A.obj t`, as an object over the common base. -/
abbrev toComma {t : K} (c : CostructuredArrow g (A.obj t).base) : Comma g (A ⋙ proj) :=
  ⟨c.left, t, c.hom⟩

/-- The object over the base of `B.obj t` in the definition of `evalAll B h`. -/
noncomputable abbrev atAll {t : K} (c : CostructuredArrow g (A.obj t).base) :
    CostructuredArrow g (B.obj t).base :=
  CostructuredArrow.mk (Y := c.left) ((Comma.natTrans g (A ⋙ proj) ≫
    Functor.whiskerLeft (Comma.snd g _) (eqToHom h.symm)).app (toComma c))

theorem atAll_hom {t : K} (c : CostructuredArrow g (A.obj t).base) :
    (atAll h c).hom = c.hom ≫ baseEq h t :=
  congrArg (c.hom ≫ ·) (eqToHom_app h.symm t)

/-- From an object over the base to the object in the definition of `evalAll`. -/
noncomputable def toAll {t : K} (c : CostructuredArrow g (A.obj t).base) :
    c ⟶ atAll (A := A) (B := A) rfl c :=
  CostructuredArrow.homMk (𝟙 _) (by
    rw [atAll_hom, g.map_id, Category.id_comp]; exact Category.comp_id _)

/-- And back, for the other family. -/
noncomputable def fromAll {t : K} (c : CostructuredArrow g (A.obj t).base)
    (c' : CostructuredArrow g (B.obj t).base) (k : c.left ⟶ c'.left)
    (w : g.map k ≫ c'.hom = c.hom ≫ baseEq h t) : atAll h c ⟶ c' :=
  CostructuredArrow.homMk k (by rw [w, atAll_hom])

variable (ζ : evalAll A rfl ⟶ evalAll B h) (hζ : Vertical f ζ)

/-- The given arrow between the values at one object. -/
def mid {t : K} (c : CostructuredArrow g (A.obj t).base) :
    (A.obj t).sec.obj (atAll (A := A) (B := A) rfl c) ⟶ (B.obj t).sec.obj (atAll h c) :=
  ζ.app (toComma c)

theorem mid_natural {t t' : K} (m : t ⟶ t') (c : CostructuredArrow g (A.obj t).base)
    (c' : CostructuredArrow g (A.obj t').base) (n : c.left ⟶ c'.left)
    (w : g.map n ≫ c'.hom = c.hom ≫ Hom.base (A.map m)) (w₁ w₂) :
    Hom.app (A.map m) (atAll (A := A) (B := A) rfl c) (atAll (A := A) (B := A) rfl c') n w₁ ≫
        mid h ζ c' =
      mid h ζ c ≫ Hom.app (B.map m) (atAll h c) (atAll h c') n w₂ :=
  ζ.naturality (X := toComma c) (Y := toComma c') ⟨n, m, w⟩

omit ζ in
theorem baseEq_natural {t t' : K} (m : t ⟶ t') :
    Hom.base (A.map m) ≫ baseEq h t' = baseEq h t ≫ Hom.base (B.map m) := by
  have := Functor.congr_hom h m
  change Hom.base (B.map m) = _ ≫ Hom.base (A.map m) ≫ _ at this
  rw [this]
  exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm

theorem Hom.app_of_eq_id {s : Sections f g} {α : s ⟶ s} (e : α = 𝟙 s)
    (c c' : CostructuredArrow g s.base) (k : c.left ⟶ c'.left) (w) (w' : g.map k ≫ c'.hom = c.hom) :
    Hom.app α c c' k w = s.sec.map (CostructuredArrow.homMk k w') := by subst e; rfl

/-- The arrow of sections that the values give. -/
noncomputable def ofValues (t : K) : Hom (A.obj t) (B.obj t) where
  base := baseEq h t
  app c c' k w := (A.obj t).sec.map (toAll c) ≫ mid h ζ c ≫
    (B.obj t).sec.map (fromAll h c c' k w)
  over c c' k w := by
    obtain ⟨e, he⟩ := hζ (toComma c)
    have he : f.map (mid h ζ c) = eqToHom e := he
    rw [f.map_comp, f.map_comp, map_over, map_over, he]
    simp only [toAll, fromAll, CostructuredArrow.homMk_left, Category.assoc, Category.id_comp,
      eqToHom_trans_assoc]
    exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans (eqToHom_trans_assoc _ _ _)
  left {b c} m c' k w w' := by
    have hm : g.map m.left ≫ c.hom = b.hom := CostructuredArrow.w m
    have v₁ : g.map m.left ≫ (atAll (A := A) (B := A) rfl c).hom =
        (atAll (A := A) (B := A) rfl b).hom := by
      rw [atAll_hom, atAll_hom, ← Category.assoc, hm]
    have v₂ : g.map m.left ≫ (atAll h c).hom = (atAll h b).hom := by
      rw [atAll_hom, atAll_hom, ← Category.assoc, hm]
    have eA := A.map_id t
    have eB := B.map_id t
    have bA : ∀ {j : J} (x : j ⟶ (A.obj t).base), x ≫ Hom.base (A.map (𝟙 t)) = x := fun x => by
      rw [eA]; exact Category.comp_id x
    have bB : ∀ {j : J} (x : j ⟶ (B.obj t).base), x ≫ Hom.base (B.map (𝟙 t)) = x := fun x => by
      rw [eB]; exact Category.comp_id x
    have n := mid_natural h ζ (𝟙 t) b c m.left (hm.trans (bA _).symm) (v₁.trans (bA _).symm)
      (v₂.trans (bB _).symm)
    rw [Hom.app_of_eq_id eA _ _ _ _ v₁, Hom.app_of_eq_id eB _ _ _ _ v₂] at n
    have e₁ : m ≫ toAll c = toAll b ≫
        (CostructuredArrow.homMk m.left v₁ : atAll (A := A) (B := A) rfl b ⟶ atAll rfl c) :=
      CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
    have e₂ : fromAll h b c' (m.left ≫ k) w' =
        (CostructuredArrow.homMk m.left v₂ : atAll h b ⟶ atAll h c) ≫ fromAll h c c' k w :=
      CostructuredArrow.hom_ext _ _ rfl
    rw [e₂, Functor.map_comp, ← Category.assoc (mid h ζ b), ← n, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← e₁, Functor.map_comp]
    simp only [Category.assoc]
  right c b c' m k w w' := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp]; rfl

include h ζ hζ in
/-- **Families of sections with isomorphic values are isomorphic**, over the base. -/
theorem exists_vertical_of_evalAll : ∃ η : A ⟶ B, Vertical proj η := by
  refine ⟨{ app := fun t => ofValues h ζ hζ t, naturality := fun t t' m => ?_ },
    fun t => ⟨(congrArg (fun F : K ⥤ J => F.obj t) h).symm, rfl⟩⟩
  refine Hom.ext' (baseEq_natural h m) fun c c' k w w' => ?_
  let b : CostructuredArrow g (A.obj t').base := push c (Hom.base (A.map m))
  let b' : CostructuredArrow g (B.obj t).base := push c (baseEq h t)
  have h₁ : g.map (𝟙 c.left) ≫ b.hom = c.hom ≫ Hom.base (A.map m) := by simp [b]
  have h₂ : g.map k ≫ c'.hom = b.hom ≫ baseEq h t' := w.trans (Category.assoc _ _ _).symm
  have h₃ : g.map (𝟙 c.left) ≫ b'.hom = c.hom ≫ baseEq h t := by simp [b']
  have h₄ : g.map k ≫ c'.hom = b'.hom ≫ Hom.base (B.map m) := w'.trans (Category.assoc _ _ _).symm
  refine (Hom.comp_app (A.map m) (ofValues h ζ hζ t') b (𝟙 _) k k (Category.id_comp _) w h₁
    h₂).trans (.trans ?_ (Hom.comp_app (ofValues h ζ hζ t) (B.map m) b' (𝟙 _) k k
      (Category.id_comp _) w' h₃ h₄).symm)
  change _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ _
  have a₁ : g.map (𝟙 c.left) ≫ (atAll (A := A) (B := A) rfl b).hom =
      (atAll (A := A) (B := A) rfl c).hom ≫ Hom.base (A.map m) := by
    rw [atAll_hom, atAll_hom, ← Category.assoc, h₁, Category.assoc, Category.assoc,
      ← baseEq_natural]
  have a₂ : g.map (𝟙 c.left) ≫ (atAll h b).hom = (atAll h c).hom ≫ Hom.base (B.map m) := by
    rw [atAll_hom, atAll_hom, ← Category.assoc, h₁, Category.assoc, Category.assoc,
      ← baseEq_natural]
  have a₃ : g.map (𝟙 c.left) ≫ (atAll (A := A) (B := A) rfl b).hom =
      c.hom ≫ Hom.base (A.map m) := by
    rw [a₁, atAll_hom]; exact congrArg (· ≫ _) (Category.comp_id _)
  have n : Hom.app (A.map m) (atAll (A := A) (B := A) rfl c) (atAll (A := A) (B := A) rfl b)
      (𝟙 (atAll (A := A) (B := A) rfl c).left) a₁ ≫ mid h ζ b =
        mid h ζ c ≫ Hom.app (B.map m) (atAll h c) (atAll h b) (𝟙 (atAll h c).left) a₂ :=
    mid_natural h ζ m c b (𝟙 _) h₁ a₁ a₂
  have r₁ := Hom.right' (A.map m) c (toAll b) (𝟙 _) (Category.comp_id _) h₁ a₃
  have l₁ := Hom.left' (A.map m) (toAll c) (atAll (A := A) (B := A) rfl b) (𝟙 _)
    (k' := 𝟙 c.left) (Category.comp_id _) a₁ a₃
  have k₁ : g.map k ≫ c'.hom = (atAll h c).hom ≫ Hom.base (B.map m) := by
    rw [atAll_hom]; exact h₄
  have r₂ := Hom.right' (B.map m) (atAll h c) (fromAll h b c' k h₂) (𝟙 _)
    (k' := k) (Category.id_comp _) a₂ k₁
  have l₂ := Hom.left' (B.map m) (fromAll h c b' (𝟙 _) h₃) c' k (Category.id_comp _) h₄ k₁
  rw [← Category.assoc, ← r₁, l₁, Category.assoc, ← Category.assoc _ (mid h ζ b),
    n, Category.assoc, ← r₂, l₂, Category.assoc, Category.assoc]

end Ext

end Sections

end Products

/-! ## From the strict pullback to the comma category -/

section Compare

variable {K : Type u₄} [Groupoid.{v₄} K] {I : Type u₂} {J : Type u₃} [Groupoid.{v₂} I]
  [Groupoid.{v₃} J] {d : K ⥤ J} {g : I ⥤ J}

noncomputable instance : Groupoid (Comma g d) := .ofIsIso fun f =>
  ⟨⟨⟨Groupoid.inv f.left, Groupoid.inv f.right, by
    have := f.w
    simp only [Groupoid.inv_eq_inv, Functor.map_inv, IsIso.inv_comp_eq]
    rw [← Category.assoc, IsIso.eq_comp_inv]; exact this.symm⟩,
    Comma.hom_ext _ _ (Groupoid.comp_inv _) (Groupoid.comp_inv _),
    Comma.hom_ext _ _ (Groupoid.inv_comp _) (Groupoid.inv_comp _)⟩⟩

/-- The functor to the comma category that a square with a transformation gives. -/
def pairing {L : Type*} [Category L] (P : L ⥤ K) (Q : L ⥤ I) (v : Q ⋙ g ⟶ P ⋙ d) :
    L ⥤ Comma g d where
  obj x := ⟨Q.obj x, P.obj x, v.app x⟩
  map m := ⟨Q.map m, P.map m, v.naturality m⟩
  map_id x := Comma.hom_ext _ _ (Q.map_id x) (P.map_id x)
  map_comp m n := Comma.hom_ext _ _ (Q.map_comp m n) (P.map_comp m n)

/-- **The strict pullback along an isofibration is equivalent to the comma category.** -/
theorem pairing_isEquivalence (hg : IsoFib g) :
    (pairing (Pb.π₁ d g) (Pb.π₂ d g) (eqToHom (Pb.w d g).symm)).IsEquivalence where
  faithful := ⟨fun {x y m n} e => Subtype.ext (Prod.ext (congrArg CommaMorphism.right e)
    (congrArg CommaMorphism.left e))⟩
  full := ⟨fun {x y} m => ⟨⟨(m.right, m.left), by
    have h : g.map m.left ≫ eqToHom y.eq.symm = eqToHom x.eq.symm ≫ d.map m.right := by
      have := m.w
      simp only [pairing, eqToHom_app] at this
      exact this
    have := (eqToHom_comp_iff _ _ _).1 h.symm
    exact (comp_eqToHom_iff _ _ _).2 (this.trans (Category.assoc _ _ _).symm)⟩, rfl⟩⟩
  essSurj := ⟨fun c => by
    obtain ⟨i, k, e⟩ := hg c.left c.hom
    have h : g.obj i = d.obj c.right := congrArg Sigma.fst e
    let x : Pb d g := ⟨c.right, i, h.symm⟩
    suffices w : g.map k ≫ eqToHom h = c.hom by
      let m : c ⟶ (pairing (Pb.π₁ d g) (Pb.π₂ d g) (eqToHom (Pb.w d g).symm)).obj x :=
        ⟨k, 𝟙 _, by
          simp only [pairing, eqToHom_app]
          exact w.trans ((congrArg (c.hom ≫ ·) (d.map_id _)).trans (Category.comp_id _)).symm⟩
      exact ⟨x, ⟨(asIso m).symm⟩⟩
    have key : ∀ {y y' : J} (p : g.obj c.left ⟶ y) (p' : g.obj c.left ⟶ y')
        (e : (⟨y, p⟩ : Σ y, g.obj c.left ⟶ y) = ⟨y', p'⟩),
        p ≫ eqToHom (congrArg Sigma.fst e) = p' := by
      rintro y y' p p' e; cases e; simp
    exact key _ _ e⟩

end Compare

/-! ## The path category -/

section PathCat

/-- The arrows of a groupoid are a groupoid. -/
noncomputable instance arrowGroupoid (A : Type u₁) [Groupoid.{v₁} A] : Groupoid (Arrow A) :=
  .ofIsIso fun f => Arrow.isIso_of_isIso_left_of_isIso_right f

end PathCat

namespace SmallGroupoid

/-- The groupoid with one object and one arrow. -/
def point : Grpd.{u, u} := .of (Discrete PUnit)

/-- The product. -/
def prod (A B : Grpd.{u, u}) : Grpd.{u, u} := .of (A × B)

/-- The point is terminal, and the products are products. -/
instance : CartesianMonoidalCategory Grpd.{u, u} :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone point, IsTerminal.ofUniqueHom (fun A => (Functor.const A).obj ⟨⟨⟩⟩)
      fun _ _ => Functor.punit_ext' _ _⟩
    fun A B => ⟨BinaryFan.mk (P := prod A B) (CategoryTheory.Prod.fst A B)
        (CategoryTheory.Prod.snd A B),
      BinaryFan.isLimitMk (fun c => Functor.prod' c.fst c.snd) (fun _ => rfl) (fun _ => rfl)
        fun c m h₁ h₂ => by rw [← h₁, ← h₂]; rfl⟩

variable {A B D : Grpd.{u, u}}

/-- The strict pullback. -/
def pullback (F : A ⟶ D) (G : B ⟶ D) : Grpd.{u, u} := .of (Pb F G)

/-- The strict pullback is a pullback. -/
theorem isPullback (F : A ⟶ D) (G : B ⟶ D) :
    IsPullback (P := pullback F G) (Pb.π₁ F G) (Pb.π₂ F G) F G :=
  ⟨⟨Pb.w F G⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => Pb.lift c.fst c.snd c.condition)
    (fun _ => rfl) (fun _ => rfl) fun _ _ h₁ h₂ => Pb.hom_ext h₁ h₂⟩⟩

/-- An isomorphism of groupoids is an acyclic isofibration. -/
theorem iso_acyclic (F : A ⟶ B) [IsIso F] : IsoFib F ∧ Functor.IsEquivalence F :=
  IsoFib.of_inverse (F := F) (G := inv F) (IsIso.hom_inv_id F) (IsIso.inv_hom_id F)

/-- The arrows of `A` are a path object of `A`. -/
noncomputable def pathObject (A : Grpd.{u, u}) :
    PathObjectFor (fun _ _ F => Functor.IsEquivalence F) (fun _ _ F => IsoFib F) A where
  obj := .of (Arrow A)
  r := { obj := fun x => Arrow.mk (𝟙 x), map := fun f => Arrow.homMk f f (by simp) }
  s := Arrow.leftFunc
  t := Arrow.rightFunc
  r_s := rfl
  r_t := rfl
  weq :=
    { faithful := ⟨fun e => congrArg CommaMorphism.left e⟩
      full := ⟨fun {x y} f => ⟨f.left,
        Arrow.hom_ext _ _ rfl ((Category.comp_id (X := x) (Y := y) _).symm.trans
          ((show _ = _ from f.w).trans (Category.id_comp (X := x) (Y := y) _)))⟩⟩
      essSurj := ⟨fun k => ⟨k.left, ⟨Arrow.isoMk (Iso.refl _) (asIso k.hom) (by simp)⟩⟩⟩ }
  fib := fun k => by
    rintro ⟨x, y⟩ ⟨f, g⟩
    exact ⟨Arrow.mk (inv f ≫ k.hom ≫ g), Arrow.homMk f g (IsIso.hom_inv_id_assoc f _), rfl⟩

/-- **The small groupoids form a path category.** -/
noncomputable instance : PathCategory Grpd.{u, u} where
  Fib A B F := IsoFib F
  Weq A B F := Functor.IsEquivalence F
  fib_comp F G hF hG := IsoFib.comp hF hG
  exists_pullback F G _ := ⟨_, _, _, isPullback F G⟩
  fib_pullback {P X Y Z a b f p} h hp := by
    have := h.isoIsPullback_hom_fst X Y (isPullback f p)
    rw [← this]
    exact IsoFib.comp (iso_acyclic _).1 (Pb.isoFib hp)
  acyclic_pullback {P X Y Z a b f p} h hp hw := by
    have := h.isoIsPullback_hom_fst X Y (isPullback f p)
    rw [← this]
    have h₁ := (iso_acyclic (h.isoIsPullback X Y (isPullback f p)).hom).2
    have h₂ := Pb.isEquivalence (F := f) hp hw
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂
  two_of_six F G H h h' := isEquivalence_of_two_of_six F G H h h'
  iso F h := iso_acyclic F
  exists_section F hF h := IsoFib.exists_section hF h
  fib_terminal A := isoFib_punit _
  exists_path A := ⟨pathObject A⟩

/-! ## Homotopies over a base -/

variable {K Y Z : Grpd.{u, u}} (p : Y ⟶ Z) [IsFib p]

/-- **Maps are homotopic over a base exactly when there is a vertical transformation between
them.** -/
theorem ho_iff {F G : K ⟶ Y} : Ho p F G ↔
    ∃ ζ : Quiver.Hom (V := K ⥤ Y) F G, Vertical p ζ := by
  constructor
  · rintro ⟨H, rfl, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_vertical (p := p) (r := Pa.r p) (s := Pa.s p) (t := Pa.t p)
      (IsWeq.out (w := Pa.r p)) (Pa.r_s p) (Pa.r_t p) (Pa.s_p p)
    exact ⟨Functor.whiskerLeft H θ, hθ.whiskerLeft H⟩
  · rintro ⟨ζ, hζ⟩
    let V : Grpd.{u, u} := .of (VerticalArrow p)
    let r : Y ⟶ V := VerticalArrow.r p
    have : IsWeq r := ⟨VerticalArrow.r_isEquivalence p⟩
    exact (exists_path_of_weq (p := p) r (x := VerticalArrow.s p) (x' := VerticalArrow.t p)
      (VerticalArrow.over p) (Ho.rfl (𝟙 Y))).pre (VerticalArrow.ofNatTrans p ζ hζ)

/-! ## Dependent products are homotopy Pi-types -/

section HasPi

variable {X I J T : Grpd.{u, u}} (f : X ⟶ I) (g : I ⟶ J) [IsFib g]

/-- The dependent product. -/
noncomputable def sections : Grpd.{u, u} := .of (Sections (X := X) (I := I) (J := J) f g)

/-- The projection of the dependent product. -/
noncomputable def sectionsProj : sections f g ⟶ J := Sections.proj

instance : IsFib (sectionsProj f g) := ⟨Sections.isoFib_proj⟩

/-- The value of a section at an object. -/
noncomputable def sectionsEval : Fp (sectionsProj f g) g ⟶ X :=
  Sections.eval (Fp.fst (sectionsProj f g) g) (Fp.snd (sectionsProj f g) g)
    (eqToHom (Fp.w (sectionsProj f g) g).symm)

omit [IsFib g] in
theorem eval_congr {K : Type*} [Category K] {A A' : K ⥤ Sections (X := X) (I := I) (J := J) f g}
    {B B' : K ⥤ I} {v : Functor.comp (D := I) B g ⟶ A ⋙ Sections.proj}
    {v' : Functor.comp (D := I) B' g ⟶ A' ⋙ Sections.proj} (hA : A = A') (hB : B = B')
    (e e') (hv : v = eqToHom e) (hv' : v' = eqToHom e') :
    Sections.eval A B v = Sections.eval A' B' v' := by subst hA hB hv hv'; rfl

omit [IsFib g] in
theorem pairing_congr {K : Type*} [Category K] {d : T ⟶ J} {P P' : K ⥤ T} {Q Q' : K ⥤ I}
    {v : Functor.comp (D := I) Q g ⟶ Functor.comp (D := T) P d}
    {v' : Functor.comp (D := I) Q' g ⟶ Functor.comp (D := T) P' d} (hP : P = P') (hQ : Q = Q')
    (e e') (hv : v = eqToHom e) (hv' : v' = eqToHom e') :
    pairing P Q v = pairing P' Q' v' := by subst hP hQ hv hv'; rfl

/-- A transformation whose values are transports is a transport. -/
theorem eq_eqToHom {K L : Type*} [Category K] [Category L] {F G : K ⥤ L} (e : F = G) (v : F ⟶ G)
    (h : ∀ k, ∃ e, v.app k = eqToHom e) : v = eqToHom e := by
  ext k; obtain ⟨_, h⟩ := h k; rw [h, eqToHom_app]

/-- The comma category of `g` and `d`. -/
noncomputable def commaObj (d : T ⟶ J) : Grpd.{u, u} := .of (Comma (A := I) (B := T) (T := J) g d)

/-- From the pullback to the comma category. -/
noncomputable def toCommaObj (d : T ⟶ J) : Fp d g ⟶ commaObj g d :=
  pairing (Fp.fst d g) (Fp.snd d g) (eqToHom (Fp.w d g).symm)

instance (d : T ⟶ J) : IsWeq (toCommaObj g d) := by
  let i := (Fp.isPullback d g).isoIsPullback T I (isPullback d g)
  have h₁ : i.hom ≫ Pb.π₁ d g = Fp.fst d g := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have h₂ : i.hom ≫ Pb.π₂ d g = Fp.snd d g := IsPullback.isoIsPullback_hom_snd _ _ _ _
  let L : (Fp d g : Grpd.{u, u}) ⥤ Pb d g := i.hom
  have e : toCommaObj g d = L ⋙ pairing (Pb.π₁ d g) (Pb.π₂ d g) (eqToHom (Pb.w d g).symm) := by
    change _ = pairing (L ⋙ Pb.π₁ d g) (L ⋙ Pb.π₂ d g)
      (Functor.whiskerLeft L (eqToHom (Pb.w d g).symm))
    exact pairing_congr g h₁.symm h₂.symm _ (congrArg (fun F => L ⋙ F) (Pb.w d g).symm) rfl
      (eq_eqToHom _ _ fun k => ⟨_, eqToHom_app _ _⟩)
  refine ⟨?_⟩
  rw [e]
  have : L.IsEquivalence := (iso_acyclic i.hom).2
  have h := pairing_isEquivalence (d := d) (IsFib.out (p := g))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this h

variable {f g}

/-- The value at all objects of the comma category. -/
noncomputable def valueAll {d : T ⟶ J} (a : T ⟶ sections f g) (h : a ≫ sectionsProj f g = d) :
    commaObj g d ⟶ X := Sections.evalAll (K := T) (d := d) a h

/-- The projection of the comma category. -/
noncomputable def commaFst (g : I ⟶ J) (d : T ⟶ J) : commaObj g d ⟶ I := Comma.fst g d

theorem valueAt_eq {d : T ⟶ J} (a : T ⟶ sections f g) (h : a ≫ sectionsProj f g = d) :
    valueAt (sectionsEval f g) d a h = toCommaObj g d ≫ valueAll a h := by
  let l : Fp d g ⟶ Fp (sectionsProj f g) g := Fp.lift (Fp.fst d g ≫ a) (Fp.snd d g)
    (by rw [Category.assoc, h, Fp.w])
  have h₁ : l ≫ Fp.fst _ _ = Fp.fst d g ≫ a := Fp.lift_fst _ _ _
  have h₂ : l ≫ Fp.snd _ _ = Fp.snd d g := Fp.lift_snd _ _ _
  let L : (Fp d g : Grpd.{u, u}) ⥤ (Fp (sectionsProj f g) g : Grpd.{u, u}) := l
  let Q : (Fp d g : Grpd.{u, u}) ⥤ Comma (A := I) (B := T) (T := J) g d := toCommaObj g d
  change Sections.eval (f := f) (g := g) (Functor.comp L (Fp.fst (sectionsProj f g) g))
      (Functor.comp L (Fp.snd (sectionsProj f g) g))
      (Functor.whiskerLeft L (eqToHom (Fp.w (sectionsProj f g) g).symm)) =
    Sections.eval (f := f) (g := g) (Functor.comp (Fp.fst d g) a) (Fp.snd d g)
      (Functor.whiskerLeft Q (Comma.natTrans g d ≫ Functor.whiskerLeft (Comma.snd g d)
        (eqToHom h.symm)))
  refine eval_congr f g h₁ h₂ (congrArg (fun F => L ⋙ F) (Fp.w (sectionsProj f g) g).symm)
    ((Fp.w d g).symm.trans (congrArg (Fp.fst d g ≫ ·) h.symm))
    (eq_eqToHom _ _ fun k => ⟨_, eqToHom_app _ _⟩) (eq_eqToHom _ _ fun k => ⟨?_, ?_⟩)
  · exact congrArg (fun F : (Fp d g : Grpd.{u, u}) ⥤ J => F.obj k)
      ((Fp.w d g).symm.trans (congrArg (Fp.fst d g ≫ ·) h.symm))
  · let v₁ : Quiver.Hom (V := (Fp d g : Grpd.{u, u}) ⥤ J) (Functor.comp (Fp.snd d g) g)
        (Functor.comp (Fp.fst d g) d) :=
      eqToHom (Fp.w d g).symm
    let v₂ : Quiver.Hom (V := T ⥤ J) d (Functor.comp a (sectionsProj f g)) := eqToHom h.symm
    have k₁ : v₁.app k = eqToHom _ := eqToHom_app _ _
    have k₂ : v₂.app ((Fp.fst d g).obj k) = eqToHom _ := eqToHom_app _ _
    change v₁.app k ≫ v₂.app ((Fp.fst d g).obj k) = _
    rw [k₁, k₂]; exact eqToHom_trans _ _

omit [IsFib g] in
theorem valueAll_over {d : T ⟶ J} (a : T ⟶ sections f g) (h : a ≫ sectionsProj f g = d) :
    valueAll a h ≫ f = commaFst g d := Sections.eval_over _ _ _

variable (f g) [IsFib f]

theorem sections_isPi : IsPi (sectionsProj f g) g f (sectionsEval f g) where
  over := Sections.eval_over _ _ _
  exists_lam {T} d x hx := by
    obtain ⟨y, hy, k⟩ := exists_extension (p := f) (toCommaObj g d) (commaFst g d) x hx
    let a : T ⟶ sections f g := Sections.lam (K := T) (d := d) (H := y) hy
    have h : a ≫ sectionsProj f g = d := rfl
    refine ⟨a, h, ?_⟩
    have e : valueAt (sectionsEval f g) d a h = toCommaObj g d ≫ y := by
      let l : Fp d g ⟶ Fp (sectionsProj f g) g := Fp.lift (Fp.fst d g ≫ a) (Fp.snd d g)
        (by rw [Category.assoc, h, Fp.w])
      have h₁ : l ≫ Fp.fst _ _ = Fp.fst d g ≫ a := Fp.lift_fst _ _ _
      have h₂ : l ≫ Fp.snd _ _ = Fp.snd d g := Fp.lift_snd _ _ _
      let L : (Fp d g : Grpd.{u, u}) ⥤ (Fp (sectionsProj f g) g : Grpd.{u, u}) := l
      change Sections.eval (f := f) (g := g) (Functor.comp L (Fp.fst (sectionsProj f g) g))
          (Functor.comp L (Fp.snd (sectionsProj f g) g))
          (Functor.whiskerLeft L (eqToHom (Fp.w (sectionsProj f g) g).symm)) =
        Sections.eval (f := f) (g := g) (Functor.comp (Fp.fst d g) a) (Fp.snd d g)
          (eqToHom (Fp.w d g).symm)
      exact eval_congr f g h₁ h₂
        (congrArg (fun F => L ⋙ F) (Fp.w (sectionsProj f g) g).symm) (Fp.w d g).symm
        (eq_eqToHom _ _ fun k => ⟨_, eqToHom_app _ _⟩) rfl
    rwa [e]
  ext {T} d a a' h h' k := by
    rw [valueAt_eq, valueAt_eq] at k
    have k := exists_path_of_weq (toCommaObj g d)
      ((valueAll_over a h).trans (valueAll_over a' h').symm) k
    obtain ⟨ζ, hζ⟩ := (ho_iff f).1 k
    subst h
    exact (ho_iff _).2 (Sections.exists_vertical_of_evalAll h' ζ hζ)

end HasPi

/-- **The path category of small groupoids has all homotopy Pi-types.** -/
theorem hasPi : HasPi Grpd.{u, u} := fun f g _ _ =>
  ⟨sections f g, sectionsProj f g, inferInstance, sectionsEval f g, sections_isPi f g⟩

/-- The groupoid of sections is also a strong homotopy Pi-type. -/
theorem sections_isStrongPi {X I J : Grpd.{u, u}} (f : X ⟶ I) (g : I ⟶ J) [IsFib f] [IsFib g] :
    IsStrongPi (sectionsProj f g) g f (sectionsEval f g) := (sections_isPi f g).isStrongPi hasPi

end SmallGroupoid

end ComputationalPaths.PathCategories
