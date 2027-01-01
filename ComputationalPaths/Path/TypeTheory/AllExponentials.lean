/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.WeakExponential
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Homotopy exponentials for all objects, but not all strong

In the path category of the small torsion groupoids (`TorsionGroupoids.lean`):

* `evaluate_isExponential`: every two objects have an ordinary homotopy exponential;
* `all_exponentials_not_strong`: but some two objects have no strong one, by
  `not_isStrongExponential`.

So extensionality in the weak form, for all function spaces between two objects, does not give the
strong form.

The function space `functions X Y` has all functors from `X` to `Y` as objects.  Its arrows are
only some of the isomorphisms, because the loops need finite order.  Choose an isomorphism between
any two isomorphic functors, such that the chosen ones compose (`link`).  An arrow is *bounded* if
it is a loop of finite order followed by the chosen isomorphism (`IsBounded`).  The loops commute,
so the bounded arrows compose, and they form a groupoid `BoundedPart` for every groupoid whose
loops commute.  It has the same objects up to isomorphism, and two general facts give the theorem:

* `BoundedPart.exists_lift`: a functor from a torsion groupoid is isomorphic to one with bounded
  values.  Move each object along an arrow to a chosen object of its component.  Then the functor
  sends every arrow to the image of a loop.
* `BoundedPart.nonempty_iso`: if two functors with bounded values are isomorphic, then they are so
  by bounded arrows.  Take the chosen arrow at the chosen object of each component.  It is natural,
  because the loops commute.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u v₁ u₁

/-! ## Chosen arrows -/

/-- In a groupoid there is a choice of an arrow between any two objects of a component, such that
the chosen arrows compose. -/
theorem exists_links (Z : Type u) [Groupoid.{v} Z] :
    ∃ k : ∀ {x y : Z}, Nonempty (x ⟶ y) → (x ⟶ y),
      ∀ {x y z : Z} (h : Nonempty (x ⟶ y)) (h' : Nonempty (y ⟶ z)) (h'' : Nonempty (x ⟶ z)),
        k h ≫ k h' = k h'' := by
  obtain ⟨b, u, hb⟩ := exists_tree Z
  refine ⟨fun {x y} h => Groupoid.inv (u x) ≫ eqToHom (hb h.some) ≫ u y, fun h h' h'' => ?_⟩
  simp

/-- The chosen arrows of a groupoid. -/
noncomputable def link {Z : Type u} [Groupoid.{v} Z] {x y : Z} (h : Nonempty (x ⟶ y)) : x ⟶ y :=
  (exists_links Z).choose h

variable {Z : Type u} [Groupoid.{v} Z]

theorem link_comp {x y z : Z} (h : Nonempty (x ⟶ y)) (h' : Nonempty (y ⟶ z))
    (h'' : Nonempty (x ⟶ z)) : link h ≫ link h' = link h'' :=
  (exists_links Z).choose_spec h h' h''

theorem link_self {x : Z} (h : Nonempty (x ⟶ x)) : link h = 𝟙 x := by
  have := link_comp h h h
  rwa [← cancel_epi (link h), Category.comp_id]

theorem link_eqToHom {x y : Z} (h : Nonempty (x ⟶ y)) (e : x = y) : link h = eqToHom e := by
  subst e; exact link_self h

theorem link_inv {x y : Z} (h : Nonempty (x ⟶ y)) (h' : Nonempty (y ⟶ x)) :
    Groupoid.inv (link h) = link h' := by
  rw [Groupoid.inv_eq_inv, IsIso.inv_eq_of_hom_inv_id]
  rw [link_comp _ _ ⟨𝟙 x⟩, link_self]

/-- An arrow is *bounded* if it differs from the chosen one by a loop of finite order. -/
def IsBounded {x y : Z} (f : x ⟶ y) : Prop :=
  IsOfFinOrder (End.of (f ≫ link ⟨Groupoid.inv f⟩))

theorem isOfFinOrder_conj {x y : Z} (f : x ⟶ y) {l : End y} (h : IsOfFinOrder l) :
    IsOfFinOrder (End.of (f ≫ l.asHom ≫ Groupoid.inv f)) := by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  have key : ∀ n : ℕ, (End.of (f ≫ l.asHom ≫ Groupoid.inv f)) ^ n =
      End.of (f ≫ (l ^ n).asHom ≫ Groupoid.inv f) := fun n => by
    induction n with
    | zero =>
        apply End.ext
        change 𝟙 x = f ≫ 𝟙 y ≫ Groupoid.inv f
        simp
    | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        apply End.ext
        change (f ≫ l.asHom ≫ Groupoid.inv f) ≫ f ≫ (l ^ n).asHom ≫ Groupoid.inv f =
          f ≫ (l.asHom ≫ (l ^ n).asHom) ≫ Groupoid.inv f
        simp
  rw [key, e]
  apply End.ext
  change f ≫ 𝟙 y ≫ Groupoid.inv f = 𝟙 x
  simp

theorem isBounded_link {x y : Z} (h : Nonempty (x ⟶ y)) : IsBounded (link h) := by
  have e : link h ≫ link ⟨Groupoid.inv (link h)⟩ = 𝟙 x := by
    rw [link_comp _ _ ⟨𝟙 x⟩, link_self]
  rw [IsBounded, e]; exact IsOfFinOrder.one

theorem isBounded_id (x : Z) : IsBounded (𝟙 x) := by
  rw [← link_self ⟨𝟙 x⟩]; exact isBounded_link _

theorem isBounded_loop {x : Z} (f : End x) : IsBounded f.asHom ↔ IsOfFinOrder f := by
  rw [IsBounded, link_self, Category.comp_id]

section Bounded

variable (hZ : Abelian Z)
include hZ

/-- Bounded arrows compose, because the loops commute. -/
theorem IsBounded.comp {x y z : Z} {f : x ⟶ y} {g : y ⟶ z} (hf : IsBounded f) (hg : IsBounded g) :
    IsBounded (f ≫ g) := by
  have h₁ := isOfFinOrder_conj (link ⟨f⟩) (l := End.of (g ≫ link ⟨Groupoid.inv g⟩)) hg
  have h₂ := (show Commute _ _ from hZ x _ _).isOfFinOrder_mul h₁ hf
  have : (f ≫ link ⟨Groupoid.inv f⟩) ≫ link ⟨f⟩ ≫ (g ≫ link ⟨Groupoid.inv g⟩) ≫
      Groupoid.inv (link ⟨f⟩) = (f ≫ g) ≫ link ⟨Groupoid.inv (f ≫ g)⟩ := by
    rw [link_inv _ ⟨Groupoid.inv f⟩, Category.assoc f, ← Category.assoc (link _) (link _),
      link_comp _ _ ⟨𝟙 y⟩, link_self, Category.id_comp, Category.assoc g,
      link_comp _ _ ⟨Groupoid.inv (f ≫ g)⟩, Category.assoc]
  exact (congrArg (fun a : x ⟶ x => IsOfFinOrder (End.of a)) this).mp h₂

/-- The bounded arrows of `Z`, for a groupoid `Z` whose loops commute. -/
structure BoundedPart {Z : Type u} [Groupoid.{v} Z] (_ : Abelian Z) where
  /-- The object of `Z`. -/
  base : Z

omit hZ in
theorem IsBounded.inv {x y : Z} {f : x ⟶ y} (hf : IsBounded f) : IsBounded (Groupoid.inv f) := by
  let a : End x := .of (f ≫ link ⟨Groupoid.inv f⟩)
  have ha : IsOfFinOrder a := hf
  have h := isOfFinOrder_conj (Groupoid.inv f) (IsOfFinOrder.inv ha)
  have : Groupoid.inv f ≫ (a⁻¹).asHom ≫
      Groupoid.inv (Groupoid.inv f) = Groupoid.inv f ≫ link ⟨Groupoid.inv (Groupoid.inv f)⟩ := by
    change Groupoid.inv f ≫ Groupoid.inv (f ≫ link ⟨Groupoid.inv f⟩) ≫ _ = _
    rw [← link_inv ⟨Groupoid.inv f⟩]
    simp
  exact (congrArg (fun b : y ⟶ y => IsOfFinOrder (End.of b)) this).mp h

/-! ## The groupoid of the bounded arrows -/

/-- The bounded arrows of `Z` are a groupoid. -/
noncomputable instance : Groupoid (BoundedPart hZ) where
  Hom x y := { f : x.base ⟶ y.base // IsBounded f }
  id _ := ⟨𝟙 _, isBounded_id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp hZ g.2⟩
  inv f := ⟨Groupoid.inv f.1, f.2.inv⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
  inv_comp _ := Subtype.ext (Groupoid.inv_comp _)
  comp_inv _ := Subtype.ext (Groupoid.comp_inv _)

/-- The bounded arrows are arrows. -/
def BoundedPart.incl : BoundedPart hZ ⥤ Z where
  obj x := x.base
  map f := f.1

theorem BoundedPart.abelian : Abelian (BoundedPart hZ) := fun x f g =>
  End.ext (Subtype.ext (congrArg End.asHom
    (hZ x.base (End.of f.asHom.1) (End.of g.asHom.1))))

/-- **The loops of the bounded part have finite order.** -/
theorem BoundedPart.torsion : Torsion (BoundedPart hZ) := fun x f => by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1
    ((isBounded_loop (x := x.base) (End.of f.asHom.1)).1 f.asHom.2)
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, End.ext (Subtype.ext ?_)⟩
  exact congrArg End.asHom ((map_pow ((BoundedPart.incl hZ).mapEnd x) f n).trans e)

variable {T : Type u₁} [Groupoid.{v₁} T]

/-- **Every functor from a torsion groupoid comes from one to the bounded part**, up to an
isomorphism. -/
theorem BoundedPart.exists_lift (hT : Torsion T) (H : T ⥤ Z) :
    ∃ G : T ⥤ BoundedPart hZ, Nonempty (G ⋙ BoundedPart.incl hZ ≅ H) := by
  obtain ⟨b, u, hb⟩ := exists_tree T
  have key : ∀ {s t : T} (_ : s = t) (w : s ⟶ t), IsBounded (H.map w) := by
    rintro s _ rfl w
    exact (isBounded_loop ((H.mapEnd s) (End.of w))).2 ((H.mapEnd s).isOfFinOrder (hT s (End.of w)))
  refine ⟨{ obj := fun t => ⟨H.obj (b t)⟩
            map := fun {s t} f => ⟨H.map (u s ≫ f ≫ Groupoid.inv (u t)), key (hb f) _⟩
            map_id := fun t => Subtype.ext ?_
            map_comp := fun f g => Subtype.ext ?_ },
    ⟨NatIso.ofComponents (fun t => H.mapIso (asIso (u t))) fun {s t} f => ?_⟩⟩
  · exact (congrArg H.map (by simp)).trans (H.map_id _)
  · exact (congrArg H.map (by simp)).trans (H.map_comp _ _)
  · change H.map (u s ≫ f ≫ Groupoid.inv (u t)) ≫ H.map (u t) = H.map (u s) ≫ H.map f
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (by simp)

/-- If one arrow carries a loop to another loop, then every arrow does, because the loops
commute. -/
theorem Abelian.loop_comp {x y : Z} {l : x ⟶ x} {l' : y ⟶ y} {f : x ⟶ y} (h : l ≫ f = f ≫ l')
    (g : x ⟶ y) : l ≫ g = g ≫ l' := by
  have c : l ≫ g ≫ Groupoid.inv f = (g ≫ Groupoid.inv f) ≫ l :=
    congrArg End.asHom (hZ x (End.of (g ≫ Groupoid.inv f)) (End.of l))
  have e : l' = Groupoid.inv f ≫ l ≫ f := by simp [h]
  have := congrArg (· ≫ f) c
  simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id] at this
  rw [this, e]

/-- **Functors to the bounded part that are isomorphic in `Z` are isomorphic.** -/
theorem BoundedPart.nonempty_iso (G G' : T ⥤ BoundedPart hZ)
    (h : Nonempty (G ⋙ BoundedPart.incl hZ ≅ G' ⋙ BoundedPart.incl hZ)) : Nonempty (G ≅ G') := by
  obtain ⟨b, u, hb⟩ := exists_tree T
  obtain ⟨ζ⟩ := h
  let K (t : T) : G.obj t ⟶ G'.obj t := ⟨link ⟨ζ.hom.app t⟩, isBounded_link _⟩
  have key : ∀ {s t : T} (_ : s = t) (w : s ⟶ t), G.map w ≫ K t = K s ≫ G'.map w := by
    rintro s _ rfl w
    exact Subtype.ext (hZ.loop_comp (ζ.hom.naturality w) _)
  refine ⟨NatIso.ofComponents
    (fun t => asIso (Groupoid.inv (G.map (u t)) ≫ K (b t) ≫ G'.map (u t))) fun {s t} f => ?_⟩
  have := key (hb f) (u s ≫ f ≫ Groupoid.inv (u t))
  simp only [Functor.map_comp, Category.assoc] at this
  simp only [asIso_hom, Category.assoc]
  have := congrArg (· ≫ G'.map (u t)) this
  simp only [Category.assoc, ← Functor.map_comp, Groupoid.inv_comp, Category.comp_id] at this
  have e : ∀ {x y : T} (g : x ⟶ y), Groupoid.inv (G.map g) = G.map (Groupoid.inv g) := fun g => by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]
  rw [Groupoid.inv_eq_inv (G.map (u s)), IsIso.eq_inv_comp, e]
  simpa only [Functor.map_comp, Category.assoc] using this

end Bounded

/-! ## The function spaces -/

/-- The functors to a groupoid are a groupoid. -/
@[reducible] noncomputable def functorGroupoid (X : Type u₁) [Category.{v₁} X] :
    Groupoid (X ⥤ Z) := .ofIsIso fun _ => NatIso.isIso_of_isIso_app _

attribute [local instance] functorGroupoid

theorem Abelian.functor (hZ : Abelian Z) (X : Type u₁) [Category.{v₁} X] :
    Abelian (X ⥤ Z) := fun F f g => End.ext (NatTrans.ext (funext fun x =>
      congrArg End.asHom (hZ (F.obj x) (End.of (f.asHom.app x)) (End.of (g.asHom.app x)))))

variable (X Y : TorsionGroupoid)

/-- The function space of `X` and `Y`: the functors, and the bounded isomorphisms between them. -/
noncomputable def functions : TorsionGroupoid :=
  ⟨BoundedPart (Y.comm.functor X.of), BoundedPart.torsion _, BoundedPart.abelian _⟩

/-- The value of a functor at an object. -/
noncomputable def evaluate : functions X Y ⊗ X ⟶ Y :=
  Functor.uncurry.obj (BoundedPart.incl (Y.comm.functor X.of))

/-- **Every two torsion groupoids have an ordinary homotopy exponential.** -/
theorem evaluate_isExponential : IsExponential (evaluate X Y) := by
  let K {T : TorsionGroupoid} (f : T ⟶ functions X Y) : T.of ⥤ X.of ⥤ Y.of :=
    Functor.comp (D := BoundedPart (Y.comm.functor X.of)) f (BoundedPart.incl _)
  have key : ∀ {T : TorsionGroupoid} (f : T ⟶ functions X Y),
      (show T.of × X.of ⥤ Y.of from (f ▷ X) ≫ evaluate X Y) = Functor.uncurry.obj (K f) :=
    fun f => rfl
  refine ⟨fun T h => ?_, fun T f g h => ?_⟩
  · obtain ⟨G, ⟨e⟩⟩ := BoundedPart.exists_lift (Y.comm.functor X.of) T.torsion
      (Functor.curry.obj h)
    exact ⟨G, (homotopic_iff _ _).2 ⟨eqToIso (key G) ≪≫ Functor.uncurry.mapIso e ≪≫
      Functor.currying.counitIso.app h⟩⟩
  · obtain ⟨e⟩ := (homotopic_iff _ _).1 h
    exact (homotopic_iff _ _).2 (BoundedPart.nonempty_iso _ _ _
      ⟨Functor.uncurry.preimageIso (eqToIso (key f).symm ≪≫ e ≪≫ eqToIso (key g))⟩)

/-- **All ordinary homotopy exponentials, but not all strong ones**: in the path category of the
small torsion groupoids every two objects have an ordinary homotopy exponential, and the numbers and
the roots of unity have no strong one. -/
theorem all_exponentials_not_strong :
    (∀ X Y : TorsionGroupoid, ∃ (E : TorsionGroupoid) (ε : E ⊗ X ⟶ Y), IsExponential ε) ∧
      ∃ X Y : TorsionGroupoid, ∀ (E : TorsionGroupoid) (ε : E ⊗ X ⟶ Y), ¬ IsStrongExponential ε :=
  ⟨fun X Y => ⟨_, _, evaluate_isExponential X Y⟩, numbers, loops, fun _ => not_isStrongExponential⟩

end ComputationalPaths.PathCategories
