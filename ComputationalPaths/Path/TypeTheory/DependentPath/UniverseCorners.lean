/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Dots
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift

/-!
# Data in a groupoid at several corners

`Dots.lean` gives each point of the base data at several corners, with arrows between them.  Here
the same is done for the points of any type `T` that does not depend on the context, with data in
any groupoid that depends on the point.  The universe is the case that is needed.

* `Fibres T`: a groupoid for each point of `T`, with strict restriction, such that data lift along
  a path by a formula that commutes with restriction.
* `Corners F Δ K`: a point of `T` in the world `Δ` with data at the corners `K`.
* `Corners.along`, `Corners.res`: restriction along functions between corners and maps of worlds.
* `Corners.glue`, `CornerCover.corners_ext`: data over a cover.
* `Corners.StdLift`: the lift of data along a path, with the arrows from its end to the data.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u v w

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {T : Ty S}

set_option linter.checkUnivs false in
/-- A groupoid for each point of `T`, with restriction and with lifts along paths. -/
structure Fibres (S : Families.{u} G) (R : Relations G) (T : Ty S) where
  /-- The type does not depend on the context. -/
  closed : ∀ σ : Nat → Tm S, T.subst σ = T
  /-- The data of a point. -/
  Fib : ∀ {Δ : World S R}, PointOf Δ T → Type v
  /-- The arrows between them. -/
  [cat : ∀ {Δ : World S R} (a : PointOf Δ T), Category.{w} (Fib a)]
  /-- Every arrow has an inverse. -/
  iso : ∀ {Δ : World S R} {a : PointOf Δ T} {x y : Fib a} (f : x ⟶ y), IsIso f
  /-- Restriction along a map of worlds. -/
  res : ∀ {Δ Δ' : World S R} (θ : Hom Δ' Δ) (a : PointOf Δ T) (b : PointOf Δ' T),
    b.1 = a.1.subst θ.sub → (Fib a ⥤ Fib b)
  /-- Restriction along the identity. -/
  res_id : ∀ {Δ : World S R} (a : PointOf Δ T) (e : a.1 = a.1.subst (Hom.id Δ).sub),
    res (.id Δ) a a e = 𝟭 _
  /-- Restriction twice. -/
  res_res : ∀ {Δ Δ' Δ'' : World S R} (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') (a : PointOf Δ T)
    (b : PointOf Δ' T) (c : PointOf Δ'' T) (e : b.1 = a.1.subst θ.sub) (e' : c.1 = b.1.subst ρ.sub)
    (e'' : c.1 = a.1.subst (θ.comp ρ).sub), res θ a b e ⋙ res ρ b c e' = res (θ.comp ρ) a c e''
  /-- Data over a path are data over any end of it. -/
  equiv : ∀ {Δ : World S R} {A : Ty S} {a b p : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))
    (x : PointOf (Δ.path h) T) (y : PointOf Δ T) (e : y.1 = x.1.subst (Hom.at h hp).sub),
    (res (.at h hp) x y e).IsEquivalence
  /-- The lift of data along a path. -/
  lift : ∀ {Δ : World S R} {A : Ty S} {a b p : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))
    (x : PointOf (Δ.path h) T) (y : PointOf Δ T), y.1 = x.1.subst (Hom.at h hp).sub → Fib y → Fib x
  /-- The arrow from the end of the lift to the data. -/
  arr : ∀ {Δ : World S R} {A : Ty S} {a b p : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))
    (x : PointOf (Δ.path h) T) (y : PointOf Δ T) (e : y.1 = x.1.subst (Hom.at h hp).sub)
      (d : Fib y),
    (res (.at h hp) x y e).obj (lift h hp x y e d) ⟶ d
  /-- The lift commutes with restriction. -/
  lift_res : ∀ {Δ Δ' : World S R} {A : Ty S} {a b p : Tm S} (h : Δ.Has a A)
    (hp : Δ.Has p (.id A a b)) (x : PointOf (Δ.path h) T) (y : PointOf Δ T)
    (e : y.1 = x.1.subst (Hom.at h hp).sub) (θ : Hom Δ' Δ) (x' : PointOf (Δ'.path (h.sub θ)) T)
    (y' : PointOf Δ' T) (ex : x'.1 = x.1.subst (Hom.over h θ (h.sub θ) rfl rfl).sub)
    (ey : y'.1 = y.1.subst θ.sub) (e' : y'.1 = x'.1.subst (Hom.at (h.sub θ) (hp.sub' θ)).sub)
    (d : Fib y), (res (.over h θ (h.sub θ) rfl rfl) x x' ex).obj (lift h hp x y e d) =
      lift (h.sub θ) (hp.sub' θ) x' y' e' ((res θ y y' ey).obj d)
  /-- The arrow commutes with restriction. -/
  arr_res : ∀ {Δ Δ' : World S R} {A : Ty S} {a b p : Tm S} (h : Δ.Has a A)
    (hp : Δ.Has p (.id A a b)) (x : PointOf (Δ.path h) T) (y : PointOf Δ T)
    (e : y.1 = x.1.subst (Hom.at h hp).sub) (θ : Hom Δ' Δ) (x' : PointOf (Δ'.path (h.sub θ)) T)
    (y' : PointOf Δ' T) (_ : x'.1 = x.1.subst (Hom.over h θ (h.sub θ) rfl rfl).sub)
    (ey : y'.1 = y.1.subst θ.sub) (e' : y'.1 = x'.1.subst (Hom.at (h.sub θ) (hp.sub' θ)).sub)
    (d : Fib y), HEq ((res θ y y' ey).map (arr h hp x y e d))
      (arr (h.sub θ) (hp.sub' θ) x' y' e' ((res θ y y' ey).obj d))

attribute [instance] Fibres.cat Fibres.iso

variable (F : Fibres.{u, v, w} S R T) {Δ Δ' Δ'' : World S R}

/-- Restriction of a point. -/
def Fibres.pt (θ : Hom Δ' Δ) (a : PointOf Δ T) : PointOf Δ' T :=
  ⟨a.1.subst θ.sub, by have := a.2.sub θ; rwa [F.closed] at this⟩

/-- A point of `T` in the world `Δ`, with data at each corner in `K` and compatible arrows between
them. -/
structure Corners (Δ : World S R) (K : Type) where
  /-- The point. -/
  pt : PointOf Δ T
  /-- The data at the corners. -/
  obj : K → F.Fib pt
  /-- The arrows between them. -/
  map : ∀ k l, obj k ⟶ obj l
  /-- The arrows are compatible. -/
  map_comp : ∀ k l m, map k l ≫ map l m = map k m

variable {F}

namespace Corners

variable {K K' K'' : Type}

theorem map_self (D : Corners F Δ K) (k : K) : D.map k k = 𝟙 _ := by
  have := D.map_comp k k k
  rwa [← cancel_epi (D.map k k), Category.comp_id]

theorem ext' {D D' : Corners F Δ K} (hp : D.pt = D'.pt) (ho : ∀ k, HEq (D.obj k) (D'.obj k))
    (hm : ∀ k l, HEq (D.map k l) (D'.map k l)) : D = D' := by
  obtain ⟨p, o, m, c⟩ := D
  obtain ⟨p', o', m', c'⟩ := D'
  dsimp only at hp hm ho
  subst hp
  obtain rfl : o = o' := funext fun k => eq_of_heq (ho k)
  obtain rfl : m = m' := funext fun k => funext fun l => eq_of_heq (hm k l)
  rfl

/-- Restriction along a function between corners. -/
def along (f : K' → K) (D : Corners F Δ K) : Corners F Δ K' :=
  ⟨D.pt, fun k => D.obj (f k), fun k l => D.map (f k) (f l), fun _ _ _ => D.map_comp _ _ _⟩

/-- The image under a functor to the data of another point. -/
def push (D : Corners F Δ K) (b : PointOf Δ' T) (P : F.Fib D.pt ⥤ F.Fib b) : Corners F Δ' K :=
  ⟨b, fun k => P.obj (D.obj k), fun k l => P.map (D.map k l),
    fun k l m => by rw [← Functor.map_comp, D.map_comp]⟩

/-- Restriction along a map of worlds. -/
def res (θ : Hom Δ' Δ) (D : Corners F Δ K) : Corners F Δ' K :=
  D.push (F.pt θ D.pt) (F.res θ _ _ rfl)

theorem res_eq (θ : Hom Δ' Δ) (D : Corners F Δ K) (b : PointOf Δ' T)
    (e : b.1 = D.pt.1.subst θ.sub) :
    D.res θ = D.push b (F.res θ _ _ e) := by
  obtain rfl : b = F.pt θ D.pt := Subtype.ext e
  rfl

theorem pt_eq {f : K' → K} {g : K' → K''} {D : Corners F Δ K} {D' : Corners F Δ K''}
    (h : D.along f = D'.along g) : D.pt = D'.pt := by
  have := congrArg Corners.pt h; exact this

theorem obj_heq {D D' : Corners F Δ K} (h : D = D') (k : K) : HEq (D.obj k) (D'.obj k) := by
  subst h; rfl

theorem map_heq {D D' : Corners F Δ K} (h : D = D') (k l : K) : HEq (D.map k l) (D'.map k l) := by
  subst h; rfl

theorem along_id (D : Corners F Δ K) : D.along id = D := rfl

theorem along_along (f : K' → K) (g : K'' → K') (D : Corners F Δ K) :
    (D.along f).along g = D.along (f ∘ g) := rfl

theorem along_res (f : K' → K) (θ : Hom Δ' Δ) (D : Corners F Δ K) :
    (D.res θ).along f = (D.along f).res θ := rfl

theorem res_id (D : Corners F Δ K) : D.res (.id Δ) = D := by
  rw [D.res_eq (.id Δ) D.pt (Exp.subst_var _).symm]
  exact congrArg (D.push D.pt) (F.res_id D.pt _)

theorem res_res (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') (D : Corners F Δ K) :
    (D.res θ).res ρ = D.res (θ.comp ρ) := by
  have e : (F.pt ρ (F.pt θ D.pt)).1 = D.pt.1.subst (θ.comp ρ).sub := Exp.subst_subst _ _ _
  rw [D.res_eq (θ.comp ρ) _ e, ← F.res_res θ ρ D.pt (F.pt θ D.pt) _ rfl rfl]; rfl

/-- Data at the corners from one datum with arrows to all of them. -/
noncomputable def star {a : PointOf Δ T} (o : F.Fib a) (obj : K → F.Fib a)
    (arr : ∀ k, o ⟶ obj k) : Corners F Δ K :=
  ⟨a, obj, fun k l => inv (arr k) ≫ arr l, fun k l m => by simp⟩

/-- All data come from one datum with arrows to all of them. -/
theorem eq_star (D : Corners F Δ K) (k₀ : K) : D = star (D.obj k₀) D.obj (D.map k₀) := by
  refine ext' rfl (fun _ => HEq.rfl) fun k l => heq_of_eq ?_
  change _ = inv (D.map k₀ k) ≫ D.map k₀ l
  rw [IsIso.eq_inv_comp, D.map_comp]

/-- Data with the same objects are equal if the arrows from one corner are. -/
theorem ext_of {D D' : Corners F Δ K} (k₀ : K) (hp : D.pt = D'.pt)
    (ho : ∀ k, HEq (D.obj k) (D'.obj k)) (hm : ∀ k, HEq (D.map k₀ k) (D'.map k₀ k)) : D = D' := by
  rw [D.eq_star k₀, D'.eq_star k₀]
  obtain ⟨p, o, m, c⟩ := D
  obtain ⟨p', o', m', c'⟩ := D'
  dsimp only at hp hm ho ⊢
  subst hp
  obtain rfl : o = o' := funext fun k => eq_of_heq (ho k)
  rw [show m k₀ = m' k₀ from funext fun k => eq_of_heq (hm k)]

/-- Data are determined by their restriction along a surjective function. -/
theorem ext_surj {f : K' → K} (s : Function.Surjective f) {D D' : Corners F Δ K}
    (h : D.along f = D'.along f) : D = D' := by
  refine ext' (pt_eq h) (fun k => ?_) fun k l => ?_
  · obtain ⟨k, rfl⟩ := s k; exact obj_heq h k
  · obtain ⟨k, rfl⟩ := s k; obtain ⟨l, rfl⟩ := s l; exact map_heq h k l

end Corners

/-! ## Covers -/

section Cover

variable {U U' W K : Type} {i : U → K} {j : U' → K} {a : W → U} {b : W → U'}

/-- **Data over a cover are determined by the two parts.** -/
theorem CornerCover.corners_ext (c : CornerCover i j a b) {D D' : Corners F Δ K}
    (h : D.along i = D'.along i) (h' : D.along j = D'.along j) : D = D' := by
  obtain ⟨w⟩ := c.nonempty
  refine Corners.ext_of (i (a w)) (Corners.pt_eq h) (fun k => ?_) fun k => ?_
  · rcases c.cover k with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Corners.obj_heq h u
    · exact Corners.obj_heq h' u
  · rcases c.cover k with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Corners.map_heq h _ u
    · rw [c.comm]; exact Corners.map_heq h' _ u

/-- **Data over the two parts of a cover that agree on the common part come from data.** -/
theorem Corners.glue (c : CornerCover i j a b) (D : Corners F Δ U) (D' : Corners F Δ U')
    (h : D.along a = D'.along b) : ∃ E : Corners F Δ K, E.along i = D ∧ E.along j = D' := by
  classical
  obtain ⟨w⟩ := c.nonempty
  have hp : D.pt = D'.pt := pt_eq h
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp
  subst hp
  have hm := map_heq h
  simp only [along, Corners.mk.injEq, heq_eq_eq, true_and] at h hm
  obtain ⟨ho, -⟩ := h
  -- the data at a corner, with the arrow from the common corner
  let P : K → (x : F.Fib p) × (o (a w) ⟶ x) := fun k =>
    if hk : ∃ u, i u = k then ⟨o hk.choose, m (a w) _⟩
    else if hk' : ∃ u', j u' = k then ⟨o' hk'.choose, eqToHom (congrFun ho w) ≫ m' (b w) _⟩
    else ⟨o (a w), 𝟙 _⟩
  have hi : ∀ u, P (i u) = ⟨o u, m (a w) u⟩ := fun u => by
    have hk : ∃ v, i v = i u := ⟨u, rfl⟩
    have e : hk.choose = u := c.inj hk.choose_spec
    simp only [P, dif_pos hk]; rw [e]
  have hj : ∀ u, P (j u) = ⟨o' u, eqToHom (congrFun ho w) ≫ m' (b w) u⟩ := fun u => by
    by_cases hk : ∃ v, i v = j u
    · obtain ⟨v, hv⟩ := hk
      obtain ⟨w', rfl, rfl⟩ := c.pull _ _ hv
      rw [← hv, hi]
      have e := congrFun ho w'
      refine Sigma.ext e (HEq.trans (hm w w') ?_)
      exact (eqToHom_comp_heq _ _).symm
    · have hk' : ∃ v, j v = j u := ⟨u, rfl⟩
      have e : hk'.choose = u := c.inj' hk'.choose_spec
      simp only [P, dif_neg hk, dif_pos hk']; rw [e]
  refine ⟨star (o (a w)) (fun k => (P k).1) fun k => (P k).2, ?_, ?_⟩
  · refine (Eq.trans ?_ (eq_star ⟨p, o, m, mc⟩ (a w)).symm)
    exact congrArg (fun Q : U → (x : F.Fib p) × (o (a w) ⟶ x) =>
      star (o (a w)) (fun k => (Q k).1) fun k => (Q k).2) (funext hi)
  · have e := congrArg (fun Q : U' → (x : F.Fib p) × (o (a w) ⟶ x) =>
      star (o (a w)) (fun k => (Q k).1) fun k => (Q k).2) (funext hj)
    refine Eq.trans e (ext' rfl (fun _ => HEq.rfl) fun k l => heq_of_eq ?_)
    change inv (eqToHom _ ≫ m' (b w) k) ≫ eqToHom _ ≫ m' (b w) l = m' k l
    rw [IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_comp_eq, mc']

end Cover

namespace Corners

variable {K K' : Type}

/-! ## Data at an end of a path -/

section End

variable {A : Ty S} {a b p : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))

/-- **Data over a path are determined by their restriction to an end and by the data at single
corners.** -/
theorem lift_unique [Nonempty K] {D D' : Corners F (Δ.path h) K}
    (e : D.res (.at h hp) = D'.res (.at h hp))
    (e' : ∀ k, D.along (fun _ : Unit => k) = D'.along fun _ => k) : D = D' := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have ho := fun k => obj_heq (e' k) ()
  have hp' : D.pt = D'.pt := pt_eq (e' k₀)
  refine ext' hp' ho fun k l => ?_
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp' ho ⊢
  subst hp'
  obtain rfl : o = o' := funext fun k => eq_of_heq (ho k)
  have := F.equiv h hp p (F.pt (.at h hp) p) rfl
  exact heq_of_eq ((F.res (.at h hp) p _ rfl).map_injective (eq_of_heq (map_heq e k l)))

/-- **Data at an end of a path lift to the path, with given lifts at single corners.** -/
theorem lift_corners [Nonempty K] (D : Corners F Δ K) (L : K → Corners F (Δ.path h) Unit)
    (hL : ∀ k, (L k).pt = (L (Classical.arbitrary K)).pt)
    (e : ∀ k, (L k).res (.at h hp) = D.along fun _ => k) :
    ∃ E : Corners F (Δ.path h) K, E.res (.at h hp) = D ∧ ∀ k, E.along (fun _ => k) = L k := by
  generalize (L (Classical.arbitrary K)).pt = q at hL
  have e₁ : ∀ k, ∃ x : F.Fib q, HEq x ((L k).obj ()) := fun k => hL k ▸ ⟨_, HEq.rfl⟩
  choose x hx using e₁
  have eL : ∀ k, L k = ⟨q, fun _ => x k, fun _ _ => 𝟙 _, fun _ _ _ => Category.id_comp _⟩ :=
    fun k => by
      have h₁ := hL k
      have h₂ := hx k
      generalize L k = M at h₁ h₂
      obtain ⟨p, o, m, mc⟩ := M
      dsimp only at h₁ h₂
      subst h₁
      have h₂ := eq_of_heq h₂
      refine ext' rfl (fun _ => heq_of_eq h₂.symm) fun k l => ?_
      change HEq (m () ()) (𝟙 _)
      rw [show m () () = 𝟙 _ from map_self ⟨p, o, m, mc⟩ (), h₂]
  let P := F.res (.at h hp) q (F.pt (.at h hp) q) rfl
  have hq : F.pt (.at h hp) q = D.pt := by
    have := congrArg Corners.pt (e (Classical.arbitrary K))
    rwa [eL] at this
  have ho : ∀ k, HEq (P.obj (x k)) (D.obj k) := fun k => by
    have := e k
    rw [eL] at this
    exact obj_heq this ()
  obtain ⟨p, o, m, mc⟩ := D
  dsimp only at hq ho
  subst hq
  obtain rfl : (fun k => P.obj (x k)) = o :=
    funext fun k => eq_of_heq (ho k)
  have := F.equiv h hp q (F.pt (.at h hp) q) rfl
  refine ⟨⟨q, x, fun k l => P.preimage (m k l), fun k l n => ?_⟩, ?_, fun k => ?_⟩
  · exact P.map_injective (by simp [mc])
  · exact ext' rfl (fun _ => HEq.rfl) fun k l => heq_of_eq (P.map_preimage _)
  · rw [eL]
    refine ext' rfl (fun _ => HEq.rfl) fun _ _ => heq_of_eq (P.map_injective ?_)
    exact (P.map_preimage _).trans ((map_self ⟨_, _, m, mc⟩ k).trans (P.map_id _).symm)

end End

/-! ## Data with an arrow into them at each corner -/

section Cyl

variable {a : PointOf Δ T} (o o' : K → F.Fib a) (m : ∀ k l, o k ⟶ o l)
  (mc : ∀ k l n, m k l ≫ m l n = m k n) (c : ∀ k, o' k ⟶ o k)

/-- The object at a corner of a cylinder. -/
def cylObj (x : K × Bool) : F.Fib a := match x with
  | (k, true) => o k
  | (k, false) => o' k

/-- The arrow from a corner of a cylinder to its end. -/
def cylTo : (x : K × Bool) → (cylObj o o' x ⟶ o x.1)
  | (_, true) => 𝟙 _
  | (k, false) => c k

instance (x : K × Bool) : IsIso (cylTo o o' c x) := F.iso _

/-- The data `o` at the end of the cylinder, the data `o'` at its start, and the arrows `c` from the
start to the end. -/
noncomputable def cyl : Corners F Δ (K × Bool) where
  pt := a
  obj := cylObj o o'
  map x y := cylTo o o' c x ≫ m x.1 y.1 ≫ inv (cylTo o o' c y)
  map_comp x y z := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← mc x.1 y.1 z.1, Category.assoc]

theorem cyl_end : (cyl o o' m mc c).along (fun k => (k, true)) = ⟨a, o, m, mc⟩ := by
  refine ext' rfl (fun _ => HEq.rfl) fun k l => heq_of_eq ?_
  change 𝟙 _ ≫ m k l ≫ inv (𝟙 _) = m k l
  simp

theorem cyl_map (k : K) : (cyl o o' m mc c).map (k, false) (k, true) = c k := by
  change c k ≫ m k k ≫ inv (𝟙 _) = c k
  rw [show m k k = 𝟙 _ from map_self ⟨a, o, m, mc⟩ k]; simp

end Cyl

/-- Data over a cylinder are equal if the ends and the arrows to the ends are. -/
theorem cyl_ext {D D' : Corners F Δ (K × Bool)}
    (h : D.along (fun k => (k, true)) = D'.along fun k => (k, true)) (hp : D.pt = D'.pt)
    (ho : ∀ k, HEq (D.obj (k, false)) (D'.obj (k, false)))
    (hm : ∀ k, HEq (D.map (k, false) (k, true)) (D'.map (k, false) (k, true))) : D = D' := by
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp ho hm
  subst hp
  obtain rfl : o = o' := funext fun x => by
    rcases x with ⟨k, _ | _⟩
    · exact eq_of_heq (ho k)
    · exact eq_of_heq (obj_heq h k)
  have h := fun k l => eq_of_heq (map_heq h k l)
  simp only [heq_eq_eq] at hm
  have ht : ∀ x, m x (x.1, true) = m' x (x.1, true) := by
    rintro ⟨k, _ | _⟩
    · exact hm k
    · exact h k k
  refine ext' rfl (fun _ => HEq.rfl) fun x y => heq_of_eq ?_
  change m x y = m' x y
  rw [← cancel_mono (m y (y.1, true)), mc, ht y, mc', ← mc _ (x.1, true), ← mc' _ (x.1, true), ht x]
  exact congrArg _ (h x.1 y.1)

/-- **Data over two copies of the corners are determined by one side and by the two copies of each
single corner.** -/
theorem comb_ext [Nonempty K] {D D' : Corners F Δ (K × Bool)}
    (h : D.along (fun k => (k, false)) = D'.along fun k => (k, false))
    (h' : ∀ k, D.along (fun e : Bool => (k, e)) = D'.along fun e => (k, e)) : D = D' := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hp : D.pt = D'.pt := pt_eq h
  have ho : ∀ k, HEq (D.obj k) (D'.obj k) := fun k => obj_heq (h' k.1) k.2
  have h := map_heq h
  have h' := fun k => map_heq (h' k)
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp ho
  subst hp
  obtain rfl : o = o' := funext fun x => eq_of_heq (ho x)
  refine ext_of (k₀, false) rfl (fun _ => HEq.rfl) fun ⟨k, e⟩ => heq_of_eq ?_
  dsimp only
  rw [← mc _ (k, false), ← mc' _ (k, false)]
  exact congrArg₂ _ (eq_of_heq (h k₀ k)) (eq_of_heq (h' k false e))

/-- **Such data can be prescribed.** -/
theorem exists_comb [Nonempty K] (D : Corners F Δ K) (E : K → Corners F Δ Bool)
    (h : ∀ k, (E k).along (fun _ : Unit => false) = D.along fun _ => k) :
    ∃ C : Corners F Δ (K × Bool), C.along (fun k => (k, false)) = D ∧
      ∀ k, C.along (fun e : Bool => (k, e)) = E k := by
  have key : ∀ k, ∃ (o : F.Fib D.pt) (m : o ⟶ D.obj k), ∀ G : Corners F Δ Bool,
      G.pt = D.pt → HEq (G.obj false) (D.obj k) → HEq (G.obj true) o →
        HEq (G.map true false) m → G = E k := fun k => by
    have hk := h k
    generalize E k = G' at hk
    have hp : G'.pt = D.pt := pt_eq hk
    have e₀ := obj_heq hk ()
    obtain ⟨p, o, m, mc⟩ := D
    obtain ⟨p', o', m', mc'⟩ := G'
    dsimp only at hp
    subst hp
    have e₀ : o' false = o k := eq_of_heq e₀
    dsimp only
    refine ⟨o' true, m' true false ≫ eqToHom e₀, ?_⟩
    rintro ⟨q, r, n, nc⟩ h₁ h₂ h₃ h₄
    dsimp only at h₁ h₂ h₃ h₄
    subst h₁
    have h₂ := eq_of_heq h₂
    have h₃ := eq_of_heq h₃
    obtain rfl : r = o' := funext fun e => by
      cases e
      · exact h₂.trans e₀.symm
      · exact h₃
    refine ext_of true rfl (fun _ => HEq.rfl) fun e => heq_of_eq ?_
    cases e
    · exact eq_of_heq (h₄.trans (comp_eqToHom_heq _ _))
    · exact (map_self ⟨_, _, n, nc⟩ true).trans (map_self ⟨_, _, m', mc'⟩ true).symm
  choose o m H using key
  let C := cyl D.obj o D.map D.map_comp m
  refine ⟨C.along fun x => (x.1, !x.2), cyl_end _ _ _ _ _, fun k => H k _ rfl HEq.rfl HEq.rfl
    (heq_of_eq (cyl_map _ _ _ D.map_comp _ k))⟩

/-! ## The lift -/

section Lift

variable {A : Ty S} {a b p : Tm S} (h : Δ.Has a A) (hp : Δ.Has p (.id A a b))

/-- The lift of data at several corners.  Its arrows are the only ones that fit. -/
noncomputable def liftUp (x : PointOf (Δ.path h) T) (D : Corners F Δ K)
    (e : D.pt.1 = x.1.subst (Hom.at h hp).sub) : Corners F (Δ.path h) K :=
  haveI := F.equiv h hp x D.pt e
  { pt := x
    obj := fun k => F.lift h hp x D.pt e (D.obj k)
    map := fun k l => (F.res (.at h hp) x D.pt e).preimage
      (F.arr h hp x D.pt e (D.obj k) ≫ D.map k l ≫ inv (F.arr h hp x D.pt e (D.obj l)))
    map_comp := fun k l n => (F.res (.at h hp) x D.pt e).map_injective (by
      simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, IsIso.inv_hom_id_assoc]
      rw [← D.map_comp k l n, Category.assoc]) }

/-- The arrows from the end of the lift to the data. -/
noncomputable def liftCyl (x : PointOf (Δ.path h) T) (D : Corners F Δ K)
    (e : D.pt.1 = x.1.subst (Hom.at h hp).sub) : Corners F Δ (K × Bool) :=
  .cyl D.obj (fun k => (F.res (.at h hp) x D.pt e).obj (F.lift h hp x D.pt e (D.obj k))) D.map
    D.map_comp fun k => F.arr h hp x D.pt e (D.obj k)

theorem liftCyl_map (x : PointOf (Δ.path h) T) (D : Corners F Δ K)
    (e : D.pt.1 = x.1.subst (Hom.at h hp).sub) (k : K) :
    (liftCyl h hp x D e).map (k, false) (k, true) = F.arr h hp x D.pt e (D.obj k) :=
  cyl_map _ _ _ D.map_comp _ k

theorem liftCyl_end (x : PointOf (Δ.path h) T) (D : Corners F Δ K)
    (e : D.pt.1 = x.1.subst (Hom.at h hp).sub) :
    (liftCyl h hp x D e).along (fun k => (k, true)) = D := cyl_end _ _ _ D.map_comp _

/-- `Y` is the lift of the data `D` of `u[b, p]` to `u`, and `κ` gives the arrows to `D` from the
restriction of `Y`. -/
def StdLift (u : Tm S) (D : Corners F Δ K) (Y : Corners F (Δ.path h) K)
    (κ : Corners F Δ (K × Bool)) : Prop :=
  ∃ (x : PointOf (Δ.path h) T) (e : D.pt.1 = x.1.subst (Hom.at h hp).sub), x.1 = u ∧
    Y = liftUp h hp x D e ∧ κ = liftCyl h hp x D e

namespace StdLift

variable {h hp} {u : Tm S} {D : Corners F Δ K} {Y Y' : Corners F (Δ.path h) K}
  {κ κ' : Corners F Δ (K × Bool)}

theorem «exists» (hu : (Δ.path h).Has u T) (D : Corners F Δ K)
    (e : D.pt.1 = u.subst (Hom.at h hp).sub) : ∃ Y κ, StdLift h hp u D Y κ :=
  ⟨_, _, ⟨u, hu⟩, e, rfl, rfl, rfl⟩

theorem unique (H : StdLift h hp u D Y κ) (H' : StdLift h hp u D Y' κ') : Y = Y' ∧ κ = κ' := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H
  obtain ⟨x', e', ex, rfl, rfl⟩ := H'
  obtain rfl := Subtype.ext ex
  exact ⟨rfl, rfl⟩

theorem pt_eq (H : StdLift h hp u D Y κ) : D.pt.1 = u.subst (inst₂ b p) := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H; exact e

theorem pt_lift (H : StdLift h hp u D Y κ) : Y.pt.1 = u := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H; rfl

theorem pt_cyl (H : StdLift h hp u D Y κ) : κ.pt.1 = u.subst (Hom.at h hp).sub := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H; exact e

theorem «end» (H : StdLift h hp u D Y κ) : κ.along (fun k => (k, true)) = D := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H; exact cyl_end _ _ _ _ _

theorem start (H : StdLift h hp u D Y κ) :
    κ.along (fun k => (k, false)) = Y.res (Hom.at h hp) := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H
  rw [res_eq _ (liftUp h hp x D e) D.pt e]
  refine ext' rfl (fun _ => HEq.rfl) fun k l => heq_of_eq ?_
  have := F.equiv h hp x D.pt e
  exact ((F.res (.at h hp) x D.pt e).map_preimage _).symm

theorem along (H : StdLift h hp u D Y κ) (f : K' → K) :
    StdLift h hp u (D.along f) (Y.along f) (κ.along (Prod.map f id)) := by
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H
  refine ⟨x, e, rfl, rfl, ?_⟩
  refine cyl_ext ?_ rfl (fun _ => HEq.rfl) fun k => ?_
  · refine Eq.trans ?_ (liftCyl_end h hp x (D.along f) e).symm
    exact congrArg (fun D : Corners F Δ K => D.along f) (liftCyl_end h hp x D e)
  · exact heq_of_eq ((liftCyl_map h hp x D e (f k)).trans (liftCyl_map h hp x (D.along f) e k).symm)

theorem res [Nonempty K] (H : StdLift h hp u D Y κ) (θ : Hom Δ' Δ) :
    StdLift (h.sub θ) (hp.sub' θ) (u.subst (lift (lift θ.sub))) (D.res θ)
      (Y.res (Hom.over h θ (h.sub θ) rfl rfl)) (κ.res θ) := by
  have eo := Hom.over_sub h θ (h.sub θ) rfl rfl
  obtain ⟨x, e, rfl, rfl, rfl⟩ := H
  let x' := F.pt (Hom.over h θ (h.sub θ) rfl rfl) x
  have e' : (F.pt θ D.pt).1 = x'.1.subst (Hom.at (h.sub θ) (hp.sub' θ)).sub := by
    change D.pt.1.subst θ.sub = (x.1.subst _).subst _
    rw [e, ← Hom.subst_comp, ← Hom.subst_comp, Hom.over_at_eq h θ _ rfl rfl hp _ rfl rfl]
  have eκ : (liftCyl h hp x D e).res θ = liftCyl (h.sub θ) (hp.sub' θ) x' (D.res θ) e' := by
    have ho : ∀ k, (F.res θ D.pt (F.pt θ D.pt) rfl).obj ((F.res (.at h hp) x D.pt e).obj
        (F.lift h hp x D.pt e (D.obj k))) = (F.res (.at (h.sub θ) (hp.sub' θ)) x' _ e').obj
          (F.lift (h.sub θ) (hp.sub' θ) x' _ e' ((F.res θ D.pt (F.pt θ D.pt) rfl).obj (D.obj k))) :=
      fun k => by
        have em := Hom.over_at_eq h θ (h.sub θ) rfl rfl hp (hp.sub' θ) rfl rfl
        have e₁ := F.res_res (.at h hp) θ x D.pt (F.pt θ D.pt) e rfl
          (by rw [Hom.subst_comp, ← e]; rfl)
        have e₂ := F.res_res _ (.at (h.sub θ) (hp.sub' θ)) x x' (F.pt θ D.pt) rfl e'
          (by rw [em, Hom.subst_comp, ← e]; rfl)
        rw [← F.lift_res h hp x D.pt e θ x' _ rfl rfl e']
        let d := F.lift h hp x D.pt e (D.obj k)
        refine (congrArg (fun P : _ ⥤ F.Fib (F.pt θ D.pt) => P.obj d) e₁).trans (Eq.trans ?_
          (congrArg (fun P : _ ⥤ F.Fib (F.pt θ D.pt) => P.obj d) e₂).symm)
        congr 2
        exact em.symm
    refine cyl_ext ?_ rfl (fun k => heq_of_eq (ho k)) fun k => ?_
    · rw [along_res, liftCyl_end]; exact (liftCyl_end _ _ x' (D.res θ) e').symm
    · refine HEq.trans (heq_of_eq (congrArg (F.res θ D.pt (F.pt θ D.pt) rfl).map
        (liftCyl_map h hp x D e k))) ?_
      refine HEq.trans ?_ (heq_of_eq (liftCyl_map _ _ x' (D.res θ) e' k).symm)
      exact F.arr_res h hp x D.pt e θ x' _ rfl rfl e' _
  refine ⟨x', e', congrArg x.1.subst eo, ?_, eκ⟩
  refine lift_unique _ (hp.sub' θ) ?_ fun k => ?_
  · have H : StdLift h hp x.1 D (liftUp h hp x D e) (liftCyl h hp x D e) := ⟨x, e, rfl, rfl, rfl⟩
    have H' : StdLift (h.sub θ) (hp.sub' θ) x'.1 (D.res θ) (liftUp (h.sub θ) (hp.sub' θ) x' _ e')
      (liftCyl (h.sub θ) (hp.sub' θ) x' _ e') := ⟨x', e', rfl, rfl, rfl⟩
    rw [res_res, Hom.over_at_eq h θ _ rfl rfl hp _ rfl rfl, ← res_res, ← H.start, ← H'.start, ← eκ,
      along_res]
  · refine ext' rfl (fun _ => heq_of_eq (F.lift_res h hp x D.pt e θ x' _ rfl rfl e' _))
      fun _ _ => ?_
    rw [map_self, map_self]
    exact id_heq (F.lift_res h hp x D.pt e θ x' _ rfl rfl e' _)
where
  id_heq {C : Type v} [Category.{w} C] {x y : C} (h : x = y) : HEq (𝟙 x) (𝟙 y) := by
    subst h; rfl

end StdLift

end Lift

end Corners

end ComputationalPaths.DependentPath
