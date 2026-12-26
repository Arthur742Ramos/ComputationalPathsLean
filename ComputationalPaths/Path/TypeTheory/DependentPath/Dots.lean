/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PointData

/-!
# Data of a point at several corners

The proof that every closed path between paths comes from a derivation gives each point of the
base a value.  A value lives at a world `Δ` and a type `K` of *corners*: it is one datum of the
point for each corner, with compatible arrows between them.  So over one corner it is a datum,
over two corners it is an arrow, and over the corners of a square it is a square that commutes.

* `Dots Δ K`: a point of the base with data at the corners `K`.
* `Dots.along f`, `Dots.res θ`: restriction along a function between corners and along a map of
  worlds.  Both are strictly functorial, and they commute.
* `CornerCover`: the corners `K` are covered by two parts that meet.  `Dots.glue` puts data over
  the two parts together, and `CornerCover.dots_ext` says that this is the only way.
* `Dots.lift`: along a map of worlds that loses nothing, data are determined by their restriction
  and by lifts at single corners.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' Δ'' : World S X.rel}

/-! ## Equality of arrows over different points -/

/-- Arrows between data are equal if their representatives are. -/
theorem World.Data.cls_heq {a a' : PointOf Δ .base} {x y : Δ.Data a} {x' y' : Δ.Data a'}
    (ha : a.1 = a'.1) (hx : x.vertex = x'.vertex) (hx' : x.arrow.1 = x'.arrow.1)
    (hy : y.vertex = y'.vertex) (hy' : y.arrow.1 = y'.arrow.1)
    {r : BasePath X.graph x.vertex y.vertex} {r' : BasePath X.graph x'.vertex y'.vertex}
    (hr : HEq r r') {c c' : Tm S} {h h'} (hc : c = c') :
    HEq (Under.cls r (Cell.mk c h) : x ⟶ y) (Under.cls r' (Cell.mk c' h') : x' ⟶ y') := by
  obtain ⟨a, ha₀⟩ := a
  obtain ⟨a', ha₀'⟩ := a'
  obtain ⟨v, ⟨α, hα⟩⟩ := x
  obtain ⟨w, ⟨β, hβ⟩⟩ := y
  obtain ⟨v', ⟨α', hα'⟩⟩ := x'
  obtain ⟨w', ⟨β', hβ'⟩⟩ := y'
  dsimp only at ha hx hx' hy hy' hr
  subst ha hx hx' hy hy' hc
  cases hr
  rfl

/-- Data are equal if their vertices and paths are. -/
theorem World.Data.obj_heq {a a' : PointOf Δ .base} {x : Δ.Data a} {x' : Δ.Data a'}
    (ha : a.1 = a'.1) (hx : x.vertex = x'.vertex) (hx' : x.arrow.1 = x'.arrow.1) : HEq x x' := by
  obtain ⟨a, ha₀⟩ := a
  obtain ⟨a', ha₀'⟩ := a'
  obtain ⟨v, ⟨α, hα⟩⟩ := x
  obtain ⟨v', ⟨α', hα'⟩⟩ := x'
  dsimp only at ha hx hx'
  subst ha hx hx'
  rfl

/-- Restriction of arrows is strictly functorial. -/
theorem World.Data.res_res_map (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') {a : PointOf Δ .base}
    {x y : Δ.Data a} (f : x ⟶ y) :
    HEq ((Data.res ρ).map ((Data.res θ).map f)) ((Data.res (θ.comp ρ)).map f) := by
  induction f using Under.ind with | _ r φ =>
  induction φ using Cell.ind with | _ c h =>
  exact World.Data.cls_heq (x := resObj ρ (resObj θ x)) (y := resObj ρ (resObj θ y))
    (x' := resObj (θ.comp ρ) x) (y' := resObj (θ.comp ρ) y) (Exp.subst_subst _ _ _) rfl
    (Exp.subst_subst _ _ _) rfl (Exp.subst_subst _ _ _) HEq.rfl (Exp.subst_subst _ _ _)

theorem World.Data.res_id_map {a : PointOf Δ .base} {x y : Δ.Data a} (f : x ⟶ y) :
    HEq ((Data.res (.id Δ)).map f) f := by
  induction f using Under.ind with | _ r φ =>
  induction φ using Cell.ind with | _ c h =>
  exact World.Data.cls_heq (x := resObj (.id Δ) x) (y := resObj (.id Δ) y) (x' := x) (y' := y)
    (Exp.subst_var _) rfl (Exp.subst_var _) rfl (Exp.subst_var _) HEq.rfl (Exp.subst_var _)

/-! ## Data at several corners -/

/-- A point of the base in the world `Δ`, with data at each corner in `K` and compatible arrows
between them. -/
structure Dots (Δ : World S X.rel) (K : Type) where
  /-- The point. -/
  pt : PointOf Δ .base
  /-- The data at the corners. -/
  obj : K → Δ.Data pt
  /-- The arrows between them. -/
  map : ∀ k l, obj k ⟶ obj l
  /-- The arrows are compatible. -/
  map_comp : ∀ k l m, map k l ≫ map l m = map k m

namespace Dots

variable {K K' K'' : Type}

theorem map_self (D : Dots Δ K) (k : K) : D.map k k = 𝟙 _ := by
  have := D.map_comp k k k
  rwa [← cancel_epi (D.map k k), Category.comp_id]

theorem ext' {D D' : Dots Δ K} (hp : D.pt.1 = D'.pt.1)
    (hv : ∀ k, (D.obj k).vertex = (D'.obj k).vertex)
    (ha : ∀ k, (D.obj k).arrow.1 = (D'.obj k).arrow.1)
    (hm : ∀ k l, HEq (D.map k l) (D'.map k l)) : D = D' := by
  have ho : ∀ k, HEq (D.obj k) (D'.obj k) := fun k => World.Data.obj_heq hp (hv k) (ha k)
  obtain ⟨p, o, m, c⟩ := D
  obtain ⟨p', o', m', c'⟩ := D'
  dsimp only at hp hm ho
  obtain rfl : p = p' := Subtype.ext hp
  obtain rfl : o = o' := funext fun k => eq_of_heq (ho k)
  obtain rfl : m = m' := funext fun k => funext fun l => eq_of_heq (hm k l)
  rfl

/-- Restriction along a function between corners. -/
def along (f : K' → K) (D : Dots Δ K) : Dots Δ K' :=
  ⟨D.pt, fun k => D.obj (f k), fun k l => D.map (f k) (f l), fun _ _ _ => D.map_comp _ _ _⟩

/-- Restriction along a map of worlds. -/
noncomputable def res (θ : Hom Δ' Δ) (D : Dots Δ K) : Dots Δ' K :=
  ⟨bpt θ D.pt, fun k => (Data.res θ).obj (D.obj k), fun k l => (Data.res θ).map (D.map k l),
    fun k l m => by rw [← Functor.map_comp, D.map_comp]⟩

theorem pt_eq {f : K' → K} {g : K' → K''} {D : Dots Δ K} {D' : Dots Δ K''}
    (h : D.along f = D'.along g) : D.pt = D'.pt := by
  have := congrArg Dots.pt h; exact this

theorem map_heq {D D' : Dots Δ K} (h : D = D') (k l : K) : HEq (D.map k l) (D'.map k l) := by
  subst h; rfl

theorem along_id (D : Dots Δ K) : D.along id = D := rfl

theorem along_along (f : K' → K) (g : K'' → K') (D : Dots Δ K) :
    (D.along f).along g = D.along (f ∘ g) := rfl

theorem along_res (f : K' → K) (θ : Hom Δ' Δ) (D : Dots Δ K) :
    (D.res θ).along f = (D.along f).res θ := rfl

theorem res_id (D : Dots Δ K) : D.res (.id Δ) = D :=
  ext' (Exp.subst_var _) (fun _ => rfl) (fun _ => Exp.subst_var _)
    fun k l => World.Data.res_id_map (D.map k l)

theorem res_res (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') (D : Dots Δ K) :
    (D.res θ).res ρ = D.res (θ.comp ρ) :=
  ext' (Exp.subst_subst _ _ _) (fun _ => rfl) (fun _ => Exp.subst_subst _ _ _)
    fun k l => World.Data.res_res_map θ ρ (D.map k l)

/-- Data at the corners from one datum with arrows to all of them. -/
noncomputable def star {a : PointOf Δ .base} (o : Δ.Data a) (obj : K → Δ.Data a)
    (arr : ∀ k, o ⟶ obj k) : Dots Δ K :=
  ⟨a, obj, fun k l => CategoryTheory.inv (arr k) ≫ arr l, fun k l m => by simp⟩

/-- All data come from one datum with arrows to all of them. -/
theorem eq_star (D : Dots Δ K) (k₀ : K) : D = star (D.obj k₀) D.obj (D.map k₀) := by
  refine ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l => heq_of_eq ?_
  change _ = CategoryTheory.inv (D.map k₀ k) ≫ D.map k₀ l
  rw [IsIso.eq_inv_comp, D.map_comp]

/-- Data with the same objects are equal if the arrows from one corner are. -/
theorem ext_of {D D' : Dots Δ K} (k₀ : K) (hp : D.pt.1 = D'.pt.1)
    (hv : ∀ k, (D.obj k).vertex = (D'.obj k).vertex)
    (ha : ∀ k, (D.obj k).arrow.1 = (D'.obj k).arrow.1)
    (hm : ∀ k, HEq (D.map k₀ k) (D'.map k₀ k)) : D = D' := by
  have ho : ∀ k, HEq (D.obj k) (D'.obj k) := fun k => World.Data.obj_heq hp (hv k) (ha k)
  rw [D.eq_star k₀, D'.eq_star k₀]
  obtain ⟨p, o, m, c⟩ := D
  obtain ⟨p', o', m', c'⟩ := D'
  dsimp only at hp hm ho ⊢
  obtain rfl : p = p' := Subtype.ext hp
  obtain rfl : o = o' := funext fun k => eq_of_heq (ho k)
  rw [show m k₀ = m' k₀ from funext fun k => eq_of_heq (hm k)]

/-- Data are determined by their restriction along a surjective function. -/
theorem ext_surj {f : K' → K} (s : Function.Surjective f) {D D' : Dots Δ K}
    (h : D.along f = D'.along f) : D = D' := by
  have hp := pt_eq h
  have hm := map_heq h
  have ho := fun k => (congrArg (fun E : Dots Δ K' => (E.obj k).vertex) h :)
  have ho' := fun k => (congrArg (fun E : Dots Δ K' => (E.obj k).arrow.1) h :)
  refine ext' (congrArg Subtype.val hp) (fun k => ?_) (fun k => ?_) fun k l => ?_
  · obtain ⟨k, rfl⟩ := s k; exact ho k
  · obtain ⟨k, rfl⟩ := s k; exact ho' k
  · obtain ⟨k, rfl⟩ := s k; obtain ⟨l, rfl⟩ := s l; exact hm k l

end Dots

/-! ## Covers -/

/-- The corners `K` are covered by `U` and `U'`, which have the common part `W`. -/
structure CornerCover {U U' W K : Type} (i : U → K) (j : U' → K) (a : W → U)
    (b : W → U') : Prop where
  /-- The two parts meet. -/
  nonempty : Nonempty W
  /-- The common part lies in both. -/
  comm : ∀ w, i (a w) = j (b w)
  /-- The common part is complete. -/
  pull : ∀ u u', i u = j u' → ∃ w, a w = u ∧ b w = u'
  /-- No corner of `U` occurs twice. -/
  inj : Function.Injective i
  /-- No corner of `U'` occurs twice. -/
  inj' : Function.Injective j
  /-- Every corner lies in one of the parts. -/
  cover : ∀ k, (∃ u, i u = k) ∨ ∃ u', j u' = k

namespace CornerCover

variable {U U' W K : Type} {i : U → K} {j : U' → K} {a : W → U} {b : W → U'}

/-- One more pair of corners. -/
theorem prod (c : CornerCover i j a b) (L : Type) [Nonempty L] :
    CornerCover (Prod.map i (id : L → L)) (Prod.map j id) (Prod.map a id) (Prod.map b id) where
  nonempty := ⟨c.nonempty.some, Classical.arbitrary L⟩
  comm w := Prod.ext (c.comm _) rfl
  pull := by
    rintro ⟨u, l⟩ ⟨u', l'⟩ h
    obtain ⟨w, rfl, rfl⟩ := c.pull u u' (congrArg Prod.fst h)
    obtain rfl : l = l' := congrArg Prod.snd h
    exact ⟨(w, l), rfl, rfl⟩
  inj := c.inj.prodMap Function.injective_id
  inj' := c.inj'.prodMap Function.injective_id
  cover := by
    rintro ⟨k, l⟩
    rcases c.cover k with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl ⟨(u, l), rfl⟩
    · exact .inr ⟨(u, l), rfl⟩

/-- **Data over a cover are determined by the two parts.** -/
theorem dots_ext (c : CornerCover i j a b) {D D' : Dots Δ K} (h : D.along i = D'.along i)
    (h' : D.along j = D'.along j) : D = D' := by
  obtain ⟨w⟩ := c.nonempty
  have hp : D.pt = D'.pt := Dots.pt_eq h
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp
  subst hp
  simp only [Dots.along, Dots.mk.injEq, heq_eq_eq, true_and] at h h'
  have ho : o = o' := funext fun k => by
    rcases c.cover k with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact congrFun h.1 u
    · exact congrFun h'.1 u
  subst ho
  simp only [heq_eq_eq, true_and] at h h'
  refine Dots.ext_of (i (a w)) rfl (fun _ => rfl) (fun _ => rfl) fun k => heq_of_eq ?_
  dsimp only
  rcases c.cover k with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact congrFun (congrFun h _) u
  · rw [c.comm]; exact congrFun (congrFun h' _) u

end CornerCover

namespace Dots

variable {U U' W K : Type} {i : U → K} {j : U' → K} {a : W → U} {b : W → U'}

/-- **Data over the two parts of a cover that agree on the common part come from data.** -/
theorem glue (c : CornerCover i j a b) (D : Dots Δ U) (D' : Dots Δ U')
    (h : D.along a = D'.along b) : ∃ E : Dots Δ K, E.along i = D ∧ E.along j = D' := by
  classical
  obtain ⟨w⟩ := c.nonempty
  have hp : D.pt = D'.pt := pt_eq h
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp
  subst hp
  have hm := map_heq h
  simp only [along, Dots.mk.injEq, heq_eq_eq, true_and] at h hm
  obtain ⟨ho, -⟩ := h
  -- the data at a corner, with the arrow from the common corner
  let P : K → (x : Δ.Data p) × (o (a w) ⟶ x) := fun k =>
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
    simp only [star, along, Dots.mk.injEq, heq_eq_eq, true_and]
    have : (fun u => P (i u)) = fun u => ⟨o u, m (a w) u⟩ := funext hi
    have e := congrArg (fun Q : U → (x : Δ.Data p) × (o (a w) ⟶ x) =>
      star (o (a w)) (fun k => (Q k).1) fun k => (Q k).2) this
    simpa only [star, Dots.mk.injEq, heq_eq_eq, true_and] using e
  · have : (fun u => P (j u)) = fun u => ⟨o' u, eqToHom (congrFun ho w) ≫ m' (b w) u⟩ := funext hj
    have e := congrArg (fun Q : U' → (x : Δ.Data p) × (o (a w) ⟶ x) =>
      star (o (a w)) (fun k => (Q k).1) fun k => (Q k).2) this
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · refine ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l => heq_of_eq ?_
      change CategoryTheory.inv (eqToHom _ ≫ m' (b w) k) ≫ eqToHom _ ≫ m' (b w) l = m' k l
      rw [IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_comp_eq, mc']

/-! ## Lifts along maps that lose nothing -/

variable {θ : Hom Δ' Δ}

/-- **Data are determined by their restriction along a map that loses nothing, and by the data
at single corners.** -/
theorem lift_unique (H : θ.IsEquiv) [Nonempty K] {D D' : Dots Δ K} (h : D.res θ = D'.res θ)
    (h' : ∀ k, D.along (fun _ : Unit => k) = D'.along fun _ => k) : D = D' := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hp : D.pt = D'.pt := pt_eq (h' k₀)
  obtain ⟨p, o, m, mc⟩ := D
  obtain ⟨p', o', m', mc'⟩ := D'
  dsimp only at hp
  subst hp
  have ho : o = o' := funext fun k => by
    have := h' k
    simp only [along, Dots.mk.injEq, heq_eq_eq, true_and] at this
    exact congrFun this.1 ()
  subst ho
  simp only [res, Dots.mk.injEq, heq_eq_eq, true_and] at h
  have := Data.res_isEquivalence (a := p) H
  refine ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l => heq_of_eq ?_
  exact (Data.res θ).map_injective (congrFun (congrFun h k) l)

/-- **Data lift along a map that loses nothing, with given lifts at single corners.** -/
theorem lift (H : θ.IsEquiv) (a : PointOf Δ .base) (D : Dots Δ' K) (L : K → Δ.Data a)
    (h : ∀ k, (⟨a, fun _ => L k, fun _ _ => 𝟙 _, fun _ _ _ => Category.id_comp _⟩ :
      Dots Δ Unit).res θ = D.along fun _ => k) [Nonempty K] :
    ∃ E : Dots Δ K, E.res θ = D ∧ E.pt = a ∧ ∀ k, HEq (E.obj k) (L k) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hp : bpt θ a = D.pt := congrArg Dots.pt (h k₀)
  obtain ⟨p, o, m, mc⟩ := D
  dsimp only at hp
  subst hp
  have ho : (fun k => (Data.res θ).obj (L k)) = o := funext fun k => by
    have := h k
    simp only [along, res, Dots.mk.injEq, heq_eq_eq, true_and] at this
    exact congrFun this.1 ()
  subst ho
  have := Data.res_isEquivalence (a := a) H
  refine ⟨⟨a, L, fun k l => (Data.res θ).preimage (m k l), fun k l n => ?_⟩, ?_, rfl,
    fun _ => HEq.rfl⟩
  · exact (Data.res θ).map_injective (by simp [mc])
  · refine ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l => heq_of_eq ?_
    exact (Data.res θ).map_preimage _

/-- **Data lift along a map that loses nothing, with given lifts at single corners.** -/
theorem lift_dots (H : θ.IsEquiv) [Nonempty K] (D : Dots Δ' K) (L : K → Dots Δ Unit)
    (hL : ∀ k, (L k).pt = (L (Classical.arbitrary K)).pt)
    (h : ∀ k, (L k).res θ = D.along fun _ => k) :
    ∃ E : Dots Δ K, E.res θ = D ∧ ∀ k, E.along (fun _ => k) = L k := by
  generalize (L (Classical.arbitrary K)).pt = a at hL
  have e : ∀ k, ∃ x : Δ.Data a, HEq x ((L k).obj ()) := fun k => hL k ▸ ⟨_, HEq.rfl⟩
  choose x hx using e
  have e' : ∀ k, (⟨a, fun _ => x k, fun _ _ => 𝟙 _, fun _ _ _ => Category.id_comp _⟩ :
      Dots Δ Unit) = L k := fun k => by
    have h₁ := hL k
    have h₂ := hx k
    generalize L k = M at h₁ h₂
    generalize x k = y at h₂
    obtain ⟨p, o, m, mc⟩ := M
    dsimp only at h₁ h₂
    subst h₁
    obtain rfl := eq_of_heq h₂
    exact ext' rfl (fun _ => rfl) (fun _ => rfl) fun k l =>
      heq_of_eq (map_self ⟨p, o, m, mc⟩ ()).symm
  obtain ⟨E, e₁, rfl, e₂⟩ := lift H a D x fun k => by rw [e', h]
  refine ⟨E, e₁, fun k => ?_⟩
  rw [← e' k, ← eq_of_heq (e₂ k)]
  exact ext' rfl (fun _ => rfl) (fun _ => rfl) fun _ _ => heq_of_eq (E.map_self k)

/-- The same data `x` at all corners. -/
noncomputable def const {a : PointOf Δ .base} (x : Δ.Data a) (K : Type) : Dots Δ K :=
  ⟨a, fun _ => x, fun _ _ => 𝟙 x, fun _ _ _ => Category.id_comp _⟩

end Dots

end ComputationalPaths.DependentPath
