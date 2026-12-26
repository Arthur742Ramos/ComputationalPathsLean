/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence

/-!
# Sets over a world

A type `a : univ` has to be given a meaning that says what the values of its terms are.  A term of
type `el a` in a world over `Δ` is a map to the world `Δ.more (el a)`.  So the meaning of `a` is a
set for each map to that world, which behaves well under restriction and along paths.

* `SetSystem Γ`: a set for each map to `Γ`, with restriction, such that over a path the elements
  are the same as over any end of it.
* `SetSystem.Arrow`: a family of bijections that commutes with restriction.  With these arrows the
  systems over `Γ` form a groupoid.
* `SetSystem.pull f`: restriction along a map of worlds.  It is strictly functorial.
* `Bridge f g`: two maps to `Γ` that are the two ends of a path between maps.
* `SetSystem.slide`: a bridge gives an arrow between the two restrictions of a system.
* `SetSystem.pull_isEquivalence`: restriction along a map that has an inverse up to bridges is an
  equivalence.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
  {Γ Γ' Γ'' Δ Δ' Δ'' : World S R}

/-! ## Systems of sets -/

/-- A set for each map to the world `Γ`, with restriction.  Over a path from `a` the elements are
the same as over any end of it. -/
structure SetSystem (Γ : World S R) where
  /-- The elements over a map. -/
  el : ∀ {Δ : World S R}, Hom Δ Γ → Type v
  /-- Restriction. -/
  res : ∀ {Δ Δ' : World S R} {ρ : Hom Δ Γ} {ρ' : Hom Δ' Γ} (σ : Hom Δ' Δ), ρ.comp σ = ρ' →
    el ρ → el ρ'
  /-- Restriction along the identity. -/
  res_id : ∀ {Δ : World S R} {ρ : Hom Δ Γ} (h : ρ.comp (.id Δ) = ρ) (x : el ρ), res (.id Δ) h x = x
  /-- Restriction twice. -/
  res_res : ∀ {Δ Δ' Δ'' : World S R} {ρ : Hom Δ Γ} {ρ' : Hom Δ' Γ} {ρ'' : Hom Δ'' Γ} (σ : Hom Δ' Δ)
    (τ : Hom Δ'' Δ') (h : ρ.comp σ = ρ') (h' : ρ'.comp τ = ρ'') (h'' : ρ.comp (σ.comp τ) = ρ'')
    (x : el ρ), res τ h' (res σ h x) = res (σ.comp τ) h'' x
  /-- The elements over a path are those over an end of it. -/
  bij : ∀ {Δ : World S R} {A : Ty S} {a b p : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))
    (ρ : Hom (Δ.path h) Γ), Function.Bijective (res (ρ := ρ) (.at h hp) rfl)

namespace SetSystem

variable {E F K : SetSystem.{u, v} Γ}

theorem res_inj (E : SetSystem.{u, v} Γ) {A : Ty S} {a b p : Tm S} (h : Δ.Has a A)
    (hp : Δ.Has p (.id A a b)) {ρ : Hom (Δ.path h) Γ} {ρ' : Hom Δ Γ}
    (e : ρ.comp (.at h hp) = ρ') {x y : E.el ρ} (H : E.res _ e x = E.res _ e y) : x = y := by
  subst e; exact (E.bij h hp ρ).1 H

theorem res_surj (E : SetSystem.{u, v} Γ) {A : Ty S} {a b p : Tm S} (h : Δ.Has a A)
    (hp : Δ.Has p (.id A a b)) {ρ : Hom (Δ.path h) Γ} {ρ' : Hom Δ Γ}
    (e : ρ.comp (.at h hp) = ρ') (y : E.el ρ') : ∃ x, E.res _ e x = y := by
  subst e; exact (E.bij h hp ρ).2 y

/-- A family of bijections between two systems of sets that commutes with restriction. -/
@[ext (iff := false)] structure Arrow (E F : SetSystem.{u, v} Γ) where
  /-- The functions. -/
  fn : ∀ {Δ : World S R} {ρ : Hom Δ Γ}, E.el ρ → F.el ρ
  /-- They commute with restriction. -/
  res : ∀ {Δ Δ' : World S R} {ρ : Hom Δ Γ} {ρ' : Hom Δ' Γ} (σ : Hom Δ' Δ) (h : ρ.comp σ = ρ')
    (x : E.el ρ), fn (E.res σ h x) = F.res σ h (fn x)
  /-- They are bijections. -/
  bij : ∀ {Δ : World S R} (ρ : Hom Δ Γ), Function.Bijective (fn (ρ := ρ))

instance : Category (SetSystem.{u, v} Γ) where
  Hom := Arrow
  id _ := ⟨fun x => x, fun _ _ _ => rfl, fun _ => Function.bijective_id⟩
  comp f g := ⟨fun x => g.fn (f.fn x), fun σ h x => by rw [f.res, g.res],
    fun ρ => (g.bij ρ).comp (f.bij ρ)⟩

theorem hom_ext {f g : E ⟶ F} (h : ∀ {Δ : World S R} {ρ : Hom Δ Γ} (x : E.el ρ), f.fn x = g.fn x) :
    f = g := by
  refine Arrow.ext ?_
  funext Δ ρ x; exact h x

theorem id_fn {ρ : Hom Δ Γ} (x : E.el ρ) : Arrow.fn (𝟙 E) x = x := rfl

theorem comp_fn (f : E ⟶ F) (g : F ⟶ K) {ρ : Hom Δ Γ} (x : E.el ρ) :
    (f ≫ g).fn x = g.fn (f.fn x) := rfl

/-- The inverse of an arrow. -/
noncomputable def Arrow.inv (f : E ⟶ F) : F ⟶ E where
  fn {_ ρ} y := ((f.bij ρ).2 y).choose
  res {_ _ ρ ρ'} σ h y := (f.bij ρ').1 (by
    rw [((f.bij ρ').2 _).choose_spec, f.res, ((f.bij ρ).2 y).choose_spec])
  bij ρ := ⟨fun y y' e => by
      have := congrArg f.fn e
      rwa [((f.bij ρ).2 y).choose_spec, ((f.bij ρ).2 y').choose_spec] at this,
    fun x => ⟨f.fn x, (f.bij ρ).1 ((f.bij ρ).2 _).choose_spec⟩⟩

theorem Arrow.fn_inv (f : E ⟶ F) {ρ : Hom Δ Γ} (y : F.el ρ) : f.fn (f.inv.fn y) = y :=
  ((f.bij ρ).2 y).choose_spec

instance (f : E ⟶ F) : IsIso f :=
  ⟨f.inv, hom_ext fun {_ ρ} _ => (f.bij ρ).1 (Arrow.fn_inv f _), hom_ext fun y => Arrow.fn_inv f y⟩

/-! ### Restriction along a map of worlds -/

/-- Restriction of a system along a map of worlds. -/
def pullObj (f : Hom Γ' Γ) (E : SetSystem.{u, v} Γ) : SetSystem.{u, v} Γ' where
  el ρ := E.el (f.comp ρ)
  res σ h := E.res σ (by rw [Hom.assoc, h])
  res_id _ := E.res_id _
  res_res σ τ _ _ _ := E.res_res σ τ _ _ _
  bij h hp ρ := ⟨fun _ _ e => E.res_inj h hp _ e, fun y => E.res_surj h hp _ y⟩

/-- **Restriction along a map of worlds**, for systems and arrows. -/
def pull (f : Hom Γ' Γ) : SetSystem.{u, v} Γ ⥤ SetSystem.{u, v} Γ' where
  obj := pullObj f
  map φ := ⟨fun x => φ.fn x, fun σ _ x => φ.res σ _ x, fun ρ => φ.bij (f.comp ρ)⟩

/-- A system is determined by its sets and their restrictions. -/
theorem ext' {E F : SetSystem.{u, v} Γ}
    (h : ∀ {Δ : World S R} (ρ : Hom Δ Γ), E.el ρ = F.el ρ)
    (h' : ∀ {Δ Δ' : World S R} {ρ : Hom Δ Γ} {ρ' : Hom Δ' Γ} (σ : Hom Δ' Δ) (e : ρ.comp σ = ρ')
      (x : E.el ρ), HEq (E.res σ e x) (F.res σ e (cast (h ρ) x))) : E = F := by
  obtain ⟨el, res, _, _, _⟩ := E
  obtain ⟨el', res', _, _, _⟩ := F
  obtain rfl : @el = @el' := by funext Δ ρ; exact h ρ
  obtain rfl : @res = @res' := by
    funext Δ Δ' ρ ρ' σ e x; exact eq_of_heq (h' σ e x)
  rfl

theorem res_heq (E : SetSystem.{u, v} Γ) {ρ₁ ρ₂ : Hom Δ Γ} {ρ₁' ρ₂' : Hom Δ' Γ} (σ : Hom Δ' Δ)
    (e₁ : ρ₁.comp σ = ρ₁') (e₂ : ρ₂.comp σ = ρ₂') (h : ρ₁ = ρ₂) {x : E.el ρ₁} {y : E.el ρ₂}
    (hx : HEq x y) : HEq (E.res σ e₁ x) (E.res σ e₂ y) := by
  subst h e₁ e₂; cases hx; rfl

theorem res_eq_of_heq (E : SetSystem.{u, v} Γ) {ρ : Hom Δ Γ} {ρ₁ ρ₂ : Hom Δ' Γ} {σ₁ σ₂ : Hom Δ' Δ}
    (h : σ₁ = σ₂) (e₁ : ρ.comp σ₁ = ρ₁) (e₂ : ρ.comp σ₂ = ρ₂) {x : E.el ρ} {y : E.el ρ₂}
    (H : HEq (E.res σ₁ e₁ x) y) : E.res σ₂ e₂ x = y := by
  subst h e₁ e₂; exact eq_of_heq H

theorem fn_heq (φ : E ⟶ F) {ρ₁ ρ₂ : Hom Δ Γ} (h : ρ₁ = ρ₂) {x : E.el ρ₁} {y : E.el ρ₂}
    (hx : HEq x y) : HEq (φ.fn x) (φ.fn y) := by
  subst h; cases hx; rfl

/-- Restriction twice, over worlds that are only equal. -/
theorem pull_pull_heq (f : Hom Γ' Γ) (g : Hom Γ'' Γ') {Γ₁ : World S R} (e : Γ₁ = Γ'') {k : Hom Γ₁ Γ}
    (hk : HEq k (f.comp g)) (E : SetSystem.{u, v} Γ) :
    HEq ((pull g).obj ((pull f).obj E)) ((pull k).obj E) := by
  subst e
  obtain rfl := eq_of_heq hk
  refine heq_of_eq (ext' (fun ρ => congrArg E.el (Hom.assoc f g ρ).symm) fun σ e x => ?_)
  exact E.res_heq σ _ _ (Hom.assoc f g _).symm (cast_heq _ x).symm

theorem pull_id_heq {Γ₁ : World S R} (e : Γ₁ = Γ) {k : Hom Γ₁ Γ} (hk : HEq k (Hom.id Γ))
    (E : SetSystem.{u, v} Γ) : HEq ((pull k).obj E) E := by
  subst e; obtain rfl := eq_of_heq hk; rfl

theorem arrow_heq {E E' F F' : SetSystem.{u, v} Γ} (h : E = E') (h' : F = F') {φ : E ⟶ F}
    {ψ : E' ⟶ F'} (H : ∀ {Δ : World S R} {ρ : Hom Δ Γ} (x : E.el ρ) (y : E'.el ρ), HEq x y →
      HEq (φ.fn x) (ψ.fn y)) : HEq φ ψ := by
  subst h h'
  exact heq_of_eq (hom_ext fun x => eq_of_heq (H x x HEq.rfl))

theorem pull_pull_map_heq (f : Hom Γ' Γ) (g : Hom Γ'' Γ') {Γ₁ : World S R} (e : Γ₁ = Γ'')
    {k : Hom Γ₁ Γ} (hk : HEq k (f.comp g)) (φ : E ⟶ F) :
    HEq ((pull g).map ((pull f).map φ)) ((pull k).map φ) := by
  subst e
  obtain rfl := eq_of_heq hk
  refine arrow_heq (eq_of_heq (pull_pull_heq f g rfl HEq.rfl E))
    (eq_of_heq (pull_pull_heq f g rfl HEq.rfl F)) fun {_ ρ} x y h => ?_
  exact fn_heq φ (Hom.assoc f g ρ).symm h

theorem pull_id_map_heq {Γ₁ : World S R} (e : Γ₁ = Γ) {k : Hom Γ₁ Γ} (hk : HEq k (Hom.id Γ))
    (φ : E ⟶ F) : HEq ((pull k).map φ) φ := by
  subst e; obtain rfl := eq_of_heq hk; rfl

end SetSystem

/-! ## Bridges -/

/-- Two maps to `Γ` that are the two ends of one map over a path. -/
structure Bridge (f g : Hom Γ' Γ) where
  /-- The type of the path. -/
  {ty : Ty S}
  /-- Its start. -/
  {pt : Tm S}
  /-- The end where the map is `f`. -/
  {end₀ : Tm S}
  /-- The end where the map is `g`. -/
  {end₁ : Tm S}
  /-- The path to the end where the map is `f`. -/
  {way₀ : Tm S}
  /-- The path to the end where the map is `g`. -/
  {way₁ : Tm S}
  /-- The start is typed. -/
  has : Γ'.Has pt ty
  /-- The first path is typed. -/
  has₀ : Γ'.Has way₀ (.id ty pt end₀)
  /-- The second path is typed. -/
  has₁ : Γ'.Has way₁ (.id ty pt end₁)
  /-- The map over the path. -/
  map : Hom (Γ'.path has) Γ
  /-- It is `f` at the first end. -/
  eq₀ : map.comp (.at has has₀) = f
  /-- It is `g` at the second end. -/
  eq₁ : map.comp (.at has has₁) = g

namespace Bridge

variable {f g : Hom Γ' Γ} (B : Bridge f g)

/-- The other direction. -/
def flip : Bridge g f := ⟨B.has, B.has₁, B.has₀, B.map, B.eq₁, B.eq₀⟩

/-- The map over the path, after a map of worlds. -/
def over (ρ : Hom Δ Γ') : Hom (Δ.path (B.has.sub ρ)) Γ :=
  B.map.comp (Hom.over B.has ρ (B.has.sub ρ) rfl rfl)

theorem over₀ (ρ : Hom Δ Γ') : (B.over ρ).comp (.at (B.has.sub ρ) (B.has₀.sub' ρ)) = f.comp ρ := by
  rw [over, Hom.assoc, Hom.over_at_eq B.has ρ _ rfl rfl B.has₀ _ rfl rfl, ← Hom.assoc, B.eq₀]

theorem over₁ (ρ : Hom Δ Γ') : (B.over ρ).comp (.at (B.has.sub ρ) (B.has₁.sub' ρ)) = g.comp ρ := by
  rw [over, Hom.assoc, Hom.over_at_eq B.has ρ _ rfl rfl B.has₁ _ rfl rfl, ← Hom.assoc, B.eq₁]

/-- The map between the worlds with a path. -/
def shift (ρ : Hom Δ Γ') (σ : Hom Δ' Δ) :
    Hom (Δ'.path (B.has.sub (ρ.comp σ))) (Δ.path (B.has.sub ρ)) :=
  Hom.over (B.has.sub ρ) σ (B.has.sub (ρ.comp σ)) (Hom.subst_comp _ _ _) (Hom.subst_comp _ _ _)

theorem over_shift (ρ : Hom Δ Γ') (σ : Hom Δ' Δ) :
    (B.over ρ).comp (B.shift ρ σ) = B.over (ρ.comp σ) := by
  rw [over, over, Hom.assoc]
  congr 1
  refine Hom.ext (funext fun i => ?_)
  have e := Hom.over_sub B.has ρ (B.has.sub ρ) rfl rfl
  have e' := Hom.over_sub (B.has.sub ρ) σ (B.has.sub (ρ.comp σ)) (Hom.subst_comp _ _ _)
    (Hom.subst_comp _ _ _)
  have e'' := Hom.over_sub B.has (ρ.comp σ) (B.has.sub (ρ.comp σ)) rfl rfl
  refine (congrArg₂ (fun σ τ : Nat → Tm S => (σ i).subst τ) e e').trans
    (Eq.trans ?_ (congrFun e'' i).symm)
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact lift₂_shift _ _
where
  lift₂_shift (t : Tm S) (σ : Nat → Tm S) : t.wk.wk.subst (lift (lift σ)) = (t.subst σ).wk.wk := by
    rw [wk_subst_lift, wk_subst_lift]

variable (E : SetSystem.{u, v} Γ)

/-- The elements `x` and `y` over the two ends come from one element over the path. -/
def Link (ρ : Hom Δ Γ') (x : E.el (f.comp ρ)) (y : E.el (g.comp ρ)) : Prop :=
  ∃ z : E.el (B.over ρ), E.res _ (B.over₀ ρ) z = x ∧ E.res _ (B.over₁ ρ) z = y

variable {E} {ρ : Hom Δ Γ'} {x x' : E.el (f.comp ρ)} {y y' : E.el (g.comp ρ)}

theorem Link.unique (h : B.Link E ρ x y) (h' : B.Link E ρ x y') : y = y' := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨z', e, rfl⟩ := h'
  rw [E.res_inj _ _ _ e]

theorem Link.exists (x : E.el (f.comp ρ)) : ∃ y, B.Link E ρ x y := by
  obtain ⟨z, h⟩ := E.res_surj _ _ (B.over₀ ρ) x
  exact ⟨_, z, h, rfl⟩

variable {B} in
theorem Link.flip (h : B.Link E ρ x y) : B.flip.Link E ρ y x :=
  let ⟨z, h₀, h₁⟩ := h
  ⟨z, h₁, h₀⟩

theorem Link.res (h : B.Link E ρ x y) (σ : Hom Δ' Δ) {ρ' : Hom Δ' Γ'} (e : ρ.comp σ = ρ')
    (e₀ : (f.comp ρ).comp σ = f.comp ρ') (e₁ : (g.comp ρ).comp σ = g.comp ρ') :
    B.Link E ρ' (E.res σ e₀ x) (E.res σ e₁ y) := by
  subst e
  obtain ⟨z, rfl, rfl⟩ := h
  have k : ∀ {b p : Tm S} (hp : Γ'.Has p (.id B.ty B.pt b)),
      (B.shift ρ σ).comp (.at (B.has.sub (ρ.comp σ)) (hp.sub' (ρ.comp σ))) =
        (Hom.at (B.has.sub ρ) (hp.sub' ρ)).comp σ := fun hp =>
    Hom.over_at_eq _ σ _ _ _ _ _ (Hom.subst_comp _ _ _) (Hom.subst_comp _ _ _)
  refine ⟨E.res _ (B.over_shift ρ σ) z, ?_, ?_⟩
  · have e : (B.over ρ).comp ((B.shift ρ σ).comp (.at _ (B.has₀.sub' (ρ.comp σ)))) =
        f.comp (ρ.comp σ) := by rw [← Hom.assoc, B.over_shift, B.over₀]
    rw [E.res_res _ _ _ _ e, E.res_res _ _ _ _ (by rw [← Hom.assoc, B.over₀, e₀])]
    congr 1
    exact k B.has₀
  · have e : (B.over ρ).comp ((B.shift ρ σ).comp (.at _ (B.has₁.sub' (ρ.comp σ)))) =
        g.comp (ρ.comp σ) := by rw [← Hom.assoc, B.over_shift, B.over₁]
    rw [E.res_res _ _ _ _ e, E.res_res _ _ _ _ (by rw [← Hom.assoc, B.over₁, e₁])]
    congr 1
    exact k B.has₁

/-- A bridge between equal maps. -/
def cast {f' g' : Hom Γ' Γ} (h : f = f') (h' : g = g') : Bridge f' g' :=
  ⟨B.has, B.has₀, B.has₁, B.map, B.eq₀.trans h, B.eq₁.trans h'⟩

/-- `B'` is the bridge `B`, after the maps `κ'` and `κ` of worlds. -/
structure Over {Γ₁ Γ₁' : World S R} {f' g' : Hom Γ₁' Γ₁} (B : Bridge f g) (B' : Bridge f' g')
    (κ : Hom Γ₁ Γ) (κ' : Hom Γ₁' Γ') : Prop where
  ty : B'.ty = B.ty.subst κ'.sub
  pt : B'.pt = B.pt.subst κ'.sub
  end₀ : B'.end₀ = B.end₀.subst κ'.sub
  end₁ : B'.end₁ = B.end₁.subst κ'.sub
  way₀ : B'.way₀ = B.way₀.subst κ'.sub
  way₁ : B'.way₁ = B.way₁.subst κ'.sub
  map : B.map.comp (Hom.over B.has κ' B'.has ty pt) = κ.comp B'.map

section Comm

variable {Γ₁ Γ₁' : World S R} {f' g' : Hom Γ₁' Γ₁} {B} {B' : Bridge f' g'} {κ : Hom Γ₁ Γ}
  {κ' : Hom Γ₁' Γ'} (H : B.Over B' κ κ')
include H

theorem Over.comm₀ : f.comp κ' = κ.comp f' := by
  rw [← B.eq₀, ← B'.eq₀, Hom.assoc, ← Hom.assoc κ, ← H.map, Hom.assoc,
    Hom.over_at_eq B.has κ' B'.has H.ty H.pt B.has₀ B'.has₀ H.end₀ H.way₀]

theorem Over.comm₁ : g.comp κ' = κ.comp g' := by
  rw [← B.eq₁, ← B'.eq₁, Hom.assoc, ← Hom.assoc κ, ← H.map, Hom.assoc,
    Hom.over_at_eq B.has κ' B'.has H.ty H.pt B.has₁ B'.has₁ H.end₁ H.way₁]

theorem Over.cast {f₂ g₂ : Hom Γ' Γ} {f₂' g₂' : Hom Γ₁' Γ₁} (h₁ : f = f₂) (h₂ : g = g₂)
    (h₁' : f' = f₂') (h₂' : g' = g₂') : (B.cast h₁ h₂).Over (B'.cast h₁' h₂') κ κ' :=
  ⟨H.ty, H.pt, H.end₀, H.end₁, H.way₀, H.way₁, H.map⟩

end Comm

/-- Links commute with maps of worlds. -/
theorem Over.link {Γ₁ Γ₁' : World S R} {f' g' : Hom Γ₁' Γ₁} {B : Bridge f g} {B' : Bridge f' g'}
    {κ : Hom Γ₁ Γ} {κ' : Hom Γ₁' Γ'} (H : B.Over B' κ κ') {ρ : Hom Δ Γ₁'}
    {x : E.el (f.comp (κ'.comp ρ))} {y : E.el (g.comp (κ'.comp ρ))}
    (L : B.Link E (κ'.comp ρ) x y) {x' : E.el (κ.comp (f'.comp ρ))} {y' : E.el (κ.comp (g'.comp ρ))}
    (hx : HEq x x') (hy : HEq y y') : B'.Link ((SetSystem.pull κ).obj E) ρ x' y' := by
  have et : B'.ty.subst ρ.sub = B.ty.subst (κ'.comp ρ).sub := by rw [H.ty, Hom.subst_comp]
  have ep : B'.pt.subst ρ.sub = B.pt.subst (κ'.comp ρ).sub := by rw [H.pt, Hom.subst_comp]
  let τ : Hom (Δ.path (B'.has.sub ρ)) (Δ.path (B.has.sub (κ'.comp ρ))) :=
    Hom.over _ (.id Δ) _ (et.trans (Exp.subst_var _).symm) (ep.trans (Exp.subst_var _).symm)
  have eτ : (B.over (κ'.comp ρ)).comp τ = κ.comp (B'.over ρ) := by
    rw [over, over, ← Hom.assoc, ← H.map, Hom.assoc, Hom.assoc]
    congr 1
    refine Hom.ext (funext fun i => ?_)
    have e₁ := Hom.over_sub B.has (κ'.comp ρ) (B.has.sub (κ'.comp ρ)) rfl rfl
    have e₂ := Hom.over_sub (B.has.sub (κ'.comp ρ)) (.id Δ) (B'.has.sub ρ)
      (et.trans (Exp.subst_var _).symm) (ep.trans (Exp.subst_var _).symm)
    have e₃ := Hom.over_sub B.has κ' B'.has H.ty H.pt
    have e₄ := Hom.over_sub B'.has ρ (B'.has.sub ρ) rfl rfl
    refine (congrArg₂ (fun σ τ : Nat → Tm S => (σ i).subst τ) e₁ e₂).trans
      (Eq.trans ?_ (congrArg₂ (fun σ τ : Nat → Tm S => (σ i).subst τ) e₃ e₄).symm)
    rcases i with _ | _ | i
    · rfl
    · rfl
    · refine (over_shift.lift₂_shift _ _).trans (Eq.trans ?_ (over_shift.lift₂_shift _ _).symm)
      exact congrArg (fun t : Tm S => t.wk.wk) (Exp.subst_var _)
  obtain ⟨z, rfl, rfl⟩ := L
  have k : ∀ {b p b' p' : Tm S} (hp : Γ'.Has p (.id B.ty B.pt b))
      (hp' : Γ₁'.Has p' (.id B'.ty B'.pt b')) (_ : b' = b.subst κ'.sub) (_ : p' = p.subst κ'.sub),
      τ.comp (.at (B'.has.sub ρ) (hp'.sub' ρ)) =
        Hom.at (B.has.sub (κ'.comp ρ)) (hp.sub' (κ'.comp ρ)) := fun hp hp' eb ep' =>
    (Hom.over_at_eq _ (.id Δ) _ _ _ (hp.sub' (κ'.comp ρ)) _
      (by rw [eb, ← Hom.subst_comp]; exact (Exp.subst_var _).symm)
      (by rw [ep', ← Hom.subst_comp]; exact (Exp.subst_var _).symm)).trans (Hom.comp_id _)
  have k' : ∀ {b' p' : Tm S} (hp' : Γ₁'.Has p' (.id B'.ty B'.pt b')) {ρ' : Hom Δ Γ₁}
      (_ : (B'.over ρ).comp (.at (B'.has.sub ρ) (hp'.sub' ρ)) = ρ'),
      (B.over (κ'.comp ρ)).comp (τ.comp (.at (B'.has.sub ρ) (hp'.sub' ρ))) = κ.comp ρ' :=
    fun {_ _} hp' {_} e => by rw [← Hom.assoc, eτ, Hom.assoc, e]
  exact ⟨E.res τ eτ z,
    (E.res_res _ _ _ _ (k' B'.has₀ (B'.over₀ ρ)) z).trans
      (E.res_eq_of_heq (k B.has₀ B'.has₀ H.end₀ H.way₀).symm (B.over₀ _) _ hx),
    (E.res_res _ _ _ _ (k' B'.has₁ (B'.over₁ ρ)) z).trans
      (E.res_eq_of_heq (k B.has₁ B'.has₁ H.end₁ H.way₁).symm (B.over₁ _) _ hy)⟩

end Bridge

namespace SetSystem

variable {f g : Hom Γ' Γ} (B : Bridge f g) (E : SetSystem.{u, v} Γ)

/-- **A bridge between two maps gives an arrow between the restrictions of a system.** -/
noncomputable def slide : (pull f).obj E ⟶ (pull g).obj E where
  fn x := (Bridge.Link.exists B (E := E) x).choose
  res σ e x := Bridge.Link.unique B (Bridge.Link.exists B _).choose_spec
    ((Bridge.Link.exists B x).choose_spec.res B σ e _ _)
  bij ρ := ⟨fun x x' e => by
      have h := (Bridge.Link.exists B (E := E) (ρ := ρ) x).choose_spec
      have h' := (Bridge.Link.exists B (E := E) (ρ := ρ) x').choose_spec
      exact Bridge.Link.unique B.flip h.flip (by dsimp only at e; rw [e]; exact h'.flip),
    fun y => by
      obtain ⟨x, h⟩ := Bridge.Link.exists B.flip (E := E) (ρ := ρ) y
      exact ⟨x, Bridge.Link.unique B (Bridge.Link.exists B _).choose_spec h.flip⟩⟩

theorem slide_spec {ρ : Hom Δ Γ'} (x : E.el (f.comp ρ)) :
    B.Link E ρ x ((slide B E).fn x) := (Bridge.Link.exists B (E := E) x).choose_spec

theorem slide_eq {ρ : Hom Δ Γ'} {x : E.el (f.comp ρ)} {y : E.el (g.comp ρ)} (h : B.Link E ρ x y) :
    (slide B E).fn x = y := Bridge.Link.unique B (E.slide_spec B x) h

/-- **The arrow of a bridge commutes with maps of worlds.** -/
theorem slide_over {Γ₁ Γ₁' : World S R} {f' g' : Hom Γ₁' Γ₁} {B : Bridge f g} {B' : Bridge f' g'}
    {κ : Hom Γ₁ Γ} {κ' : Hom Γ₁' Γ'} (H : B.Over B' κ κ') {ρ : Hom Δ Γ₁'}
    {x : E.el (f.comp (κ'.comp ρ))} {x' : E.el (κ.comp (f'.comp ρ))} (hx : HEq x x') :
    HEq ((slide B E).fn x) ((slide B' ((pull κ).obj E)).fn (ρ := ρ) x') := by
  have e : g.comp (κ'.comp ρ) = κ.comp (g'.comp ρ) := by
    rw [← Hom.assoc, ← Hom.assoc, H.comm₁]
  have L := H.link (E.slide_spec B x) hx (cast_heq (congrArg E.el e) _).symm
  rw [slide_eq B' ((pull κ).obj E) L]
  exact (cast_heq _ _).symm

theorem eqToHom_fn_heq {E F : SetSystem.{u, v} Γ} (h : E = F) {ρ : Hom Δ Γ} (x : E.el ρ) :
    HEq ((eqToHom h).fn x) x := by
  subst h; rfl

/-- The arrows of a bridge form an isomorphism of functors. -/
noncomputable def slideIso : pull f ≅ pull.{u, v} g :=
  NatIso.ofComponents (fun E => asIso (slide B E)) fun {E F} φ => hom_ext fun {_ ρ} x => by
    refine slide_eq B F ?_
    obtain ⟨z, h₀, h₁⟩ := E.slide_spec B (ρ := ρ) x
    refine ⟨φ.fn z, ?_, ?_⟩
    · rw [← φ.res, h₀]; rfl
    · rw [← φ.res, h₁]; rfl

/-- **Restriction twice is restriction along the composite.** -/
theorem pull_comp (f : Hom Γ' Γ) (g : Hom Γ'' Γ') : pull f ⋙ pull g = pull.{u, v} (f.comp g) :=
  Functor.hext (fun E => eq_of_heq (pull_pull_heq f g rfl HEq.rfl E))
    fun _ _ φ => pull_pull_map_heq f g rfl HEq.rfl φ

theorem pull_obj_obj (f : Hom Γ' Γ) (g : Hom Γ'' Γ') (E : SetSystem.{u, v} Γ) :
    (pull g).obj ((pull f).obj E) = (pull (f.comp g)).obj E :=
  eq_of_heq (pull_pull_heq f g rfl HEq.rfl E)

theorem pull_id : pull (Hom.id Γ) = 𝟭 (SetSystem.{u, v} Γ) :=
  Functor.hext (fun E => eq_of_heq (pull_id_heq rfl HEq.rfl E))
    fun _ _ φ => pull_id_map_heq rfl HEq.rfl φ

end SetSystem

/-- Two maps are joined by bridges. -/
def Bridged (f g : Hom Γ' Γ) : Prop := Relation.ReflTransGen (fun f g => Nonempty (Bridge f g)) f g

namespace SetSystem

theorem Bridged.nonempty_iso {f g : Hom Γ' Γ} (h : Bridged f g) :
    Nonempty (pull f ≅ pull.{u, v} g) := by
  induction h with
  | refl => exact ⟨Iso.refl _⟩
  | tail _ h ih => exact ⟨ih.some ≪≫ slideIso h.some⟩

/-- **Restriction along a map with an inverse up to bridges is an equivalence.** -/
theorem pull_isEquivalence {f : Hom Γ' Γ} (g : Hom Γ Γ') (h : Bridged (f.comp g) (.id Γ))
    (h' : Bridged (g.comp f) (.id Γ')) : (pull.{u, v} f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (pull f) (pull g)
    ((Bridged.nonempty_iso h).some.symm ≪≫ eqToIso (pull_comp f g).symm)
    (eqToIso (pull_comp g f) ≪≫ (Bridged.nonempty_iso h').some)).isEquivalence_functor

end SetSystem

end ComputationalPaths.DependentPath
