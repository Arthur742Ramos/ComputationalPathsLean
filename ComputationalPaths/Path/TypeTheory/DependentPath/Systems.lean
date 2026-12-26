/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence

/-!
# Compatible families in a system of groupoids

A *system* `P` over a category `J` is a groupoid for each object of `J`, with strictly functorial
restriction.  A compatible family has one object in every groupoid, and an arrow from each
restriction of an object to the object that belongs there.  So it need not commute strictly with
restriction, but reindexing it along a functor to `J` is strict.

* `Sys J`, `Sys.Sec P`: systems and the groupoid of compatible families.
* `Sys.Sec.ev_isEquivalence`: if `J` has an object with exactly one compatible arrow to each other
  one, then a family is given by its object there, up to isomorphism.
* `Sys.Mor`, `Sys.Sec.push`: strict maps of systems act on families.
* `Sys.Sec.lift`: a family lifts along a map of systems that is an equivalence at each object.
-/

namespace ComputationalPaths.DependentPath

open CategoryTheory

universe v w u₁ v₁ u₂ v₂ v' w'

set_option linter.checkUnivs false in
/-- A groupoid for each object of `J`, with strictly functorial restriction. -/
structure Sys (J : Type u₁) [Category.{v₁} J] where
  /-- The groupoids. -/
  Fib : J → Type v
  /-- Their arrows. -/
  [cat : ∀ x, Category.{w} (Fib x)]
  /-- Every arrow has an inverse. -/
  iso : ∀ {x : J} {d d' : Fib x} (m : d ⟶ d'), IsIso m
  /-- Restriction. -/
  step : ∀ {x y : J}, (x ⟶ y) → (Fib x ⥤ Fib y)
  /-- Restriction along the identity. -/
  step_id : ∀ x : J, step (𝟙 x) = 𝟭 _
  /-- Restriction twice. -/
  step_comp : ∀ {x y z : J} {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z}, f ≫ g = k →
    step k = step f ⋙ step g

attribute [instance] Sys.cat Sys.iso

namespace Sys

variable {J : Type u₁} [Category.{v₁} J] {J' : Type u₂} [Category.{v₂} J'] (P : Sys.{v, w} J)
  {x y z : J}

section Step

variable {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z} (h : f ≫ g = k)
include h

theorem step_obj (d : P.Fib x) : (P.step k).obj d = (P.step g).obj ((P.step f).obj d) :=
  congrArg (fun F : P.Fib x ⥤ P.Fib z => F.obj d) (P.step_comp h)

theorem step_map {d d' : P.Fib x} (m : d ⟶ d') : (P.step k).map m = eqToHom (P.step_obj h d) ≫
    (P.step g).map ((P.step f).map m) ≫ eqToHom (P.step_obj h d').symm :=
  Functor.congr_hom (P.step_comp h) m

end Step

/-- Reindexing. -/
def comap (T : J' ⥤ J) : Sys.{v, w} J' where
  Fib x := P.Fib (T.obj x)
  iso _ := P.iso _
  step f := P.step (T.map f)
  step_id x := by rw [T.map_id, P.step_id]
  step_comp h := P.step_comp (by rw [← T.map_comp, h])

/-! ## Families -/

/-- An object in every groupoid, with compatible arrows from the restrictions. -/
structure Sec where
  /-- The objects. -/
  obj : ∀ x : J, P.Fib x
  /-- The arrows. -/
  map : ∀ {x y : J} (f : x ⟶ y), (P.step f).obj (obj x) ⟶ obj y
  /-- The arrows are compatible. -/
  comp : ∀ {x y z : J} (f : x ⟶ y) (g : y ⟶ z), map (f ≫ g) =
    eqToHom (P.step_obj rfl _) ≫ (P.step g).map (map f) ≫ map g

variable {P}

namespace Sec

/-- An arrow in every groupoid, compatible with restriction. -/
@[ext] structure Hom (s t : Sec P) where
  /-- The arrows. -/
  app : ∀ x : J, s.obj x ⟶ t.obj x
  /-- They are compatible with restriction. -/
  nat : ∀ {x y : J} (f : x ⟶ y), s.map f ≫ app y = (P.step f).map (app x) ≫ t.map f

instance : Category (Sec P) where
  Hom := Hom
  id s := ⟨fun _ => 𝟙 _, fun _ => by simp⟩
  comp f g := ⟨fun x => f.app x ≫ g.app x, fun k => by
    rw [← Category.assoc, f.nat, Category.assoc, g.nat, Functor.map_comp, Category.assoc]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

variable {s s' : Sec P}

/-- Objects that commute strictly with restriction. -/
def ofEq (o : ∀ x : J, P.Fib x) (h : ∀ {x y : J} (f : x ⟶ y), (P.step f).obj (o x) = o y) :
    Sec P where
  obj := o
  map f := eqToHom (h f)
  comp f g := by simp [eqToHom_map]

theorem ofEq_map (o : ∀ x : J, P.Fib x) (h : ∀ {x y : J} (f : x ⟶ y), (P.step f).obj (o x) = o y)
    (f : x ⟶ y) : HEq ((ofEq o h).map f) (𝟙 (o y)) := eqToHom_heq (h f)
where
  eqToHom_heq {C : Type v} [Category.{w} C] {a b : C} (h : a = b) : HEq (eqToHom h) (𝟙 b) := by
    subst h; rfl

/-- An arrow between families, from its components. -/
def mkHom (app : ∀ x : J, s.obj x ⟶ s'.obj x)
    (nat : ∀ {x y : J} (f : x ⟶ y), s.map f ≫ app y = (P.step f).map (app x) ≫ s'.map f) :
    s ⟶ s' := show Hom s s' from ⟨app, nat⟩

@[ext] theorem hom_ext {m m' : s ⟶ s'} (h : ∀ x, m.app x = m'.app x) : m = m' :=
  Hom.ext (funext h)

theorem comp_app {s'' : Sec P} (m : s ⟶ s') (m' : s' ⟶ s'') (x : J) :
    (m ≫ m').app x = m.app x ≫ m'.app x := rfl

theorem id_app (s : Sec P) (x : J) : Hom.app (𝟙 s) x = 𝟙 (s.obj x) := rfl

/-- Families are equal if their objects and arrows are. -/
theorem ext_heq (h : ∀ x, s.obj x = s'.obj x)
    (h' : ∀ {x y : J} (f : x ⟶ y), HEq (s.map f) (s'.map f)) : s = s' := by
  obtain ⟨o, m, c⟩ := s
  obtain ⟨o', m', c'⟩ := s'
  obtain rfl : o = o' := funext h
  obtain rfl : @m = @m' := by funext x y f; exact eq_of_heq (h' f)
  rfl

theorem hom_heq {t t' : Sec P} (h : s = s') (h' : t = t') {m : s ⟶ t} {m' : s' ⟶ t'}
    (e : ∀ x, HEq (m.app x) (m'.app x)) : HEq m m' := by
  subst h h'; exact heq_of_eq (hom_ext fun x => eq_of_heq (e x))

/-- The inverse of an arrow. -/
noncomputable def symm (m : s ⟶ s') : s' ⟶ s := mkHom (fun x => inv (m.app x)) fun f => by
  rw [IsIso.comp_inv_eq, Category.assoc, Functor.map_inv, IsIso.eq_inv_comp, ← m.nat]

instance (m : s ⟶ s') : IsIso m :=
  ⟨symm m, hom_ext fun _ => IsIso.hom_inv_id _, hom_ext fun _ => IsIso.inv_hom_id _⟩

theorem inv_app (m : s ⟶ s') (x : J) : (inv m).app x = inv (m.app x) := by
  have : inv m = symm m := IsIso.inv_eq_of_hom_inv_id (hom_ext fun _ => IsIso.hom_inv_id _)
  rw [this]; rfl

theorem map_comp (s : Sec P) {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z} (h : f ≫ g = k) :
    s.map k = eqToHom (P.step_obj h _) ≫ (P.step g).map (s.map f) ≫ s.map g := by
  subst h; exact s.comp f g

theorem map_id (s : Sec P) (x : J) : s.map (𝟙 x) =
    eqToHom (congrArg (fun F : P.Fib x ⥤ P.Fib x => F.obj (s.obj x)) (P.step_id x)) := by
  have h := s.map_comp (Category.id_comp (𝟙 x))
  rw [Functor.congr_hom (P.step_id x)] at h
  simp only [Functor.id_map, Category.assoc, eqToHom_trans_assoc] at h
  exact eq_eqToHom _ _ _ h
where
  eq_eqToHom {C : Type v} [Category.{w} C] {c d : C} {m : c ⟶ d} [IsIso m] (e : c = d)
      (e' : c = c) (e'' : d = c) (h : m = eqToHom e' ≫ m ≫ eqToHom e'' ≫ m) : m = eqToHom e := by
    subst e
    simp only [eqToHom_refl, Category.id_comp] at h
    exact ((cancel_mono m).1 ((Category.id_comp m).trans h)).symm

/-- The object at one place. -/
def ev (x : J) : Sec P ⥤ P.Fib x where
  obj s := s.obj x
  map m := m.app x
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Families from one object -/

section First

variable {o : J} (i : ∀ x, o ⟶ x) (hi : ∀ {x y : J} (f : x ⟶ y), i x ≫ f = i y)

/-- The restrictions of one object. -/
def const (d : P.Fib o) : Sec P where
  obj x := (P.step (i x)).obj d
  map {x y} f := eqToHom (P.step_obj (hi f) d).symm
  comp f g := by simp [eqToHom_map]

/-- An arrow at `o` gives arrows everywhere. -/
noncomputable def extend (m : s.obj o ⟶ s'.obj o) : s ⟶ s' :=
  mkHom (fun x => inv (s.map (i x)) ≫ (P.step (i x)).map m ≫ s'.map (i x)) fun f => by
    rw [s.map_comp (hi f), s'.map_comp (hi f), P.step_map (hi f) m]
    simp

include hi in
/-- **A family is given by its object at `o`, up to isomorphism.** -/
theorem ev_isEquivalence (hi₀ : i o = 𝟙 o) : (ev (P := P) o).IsEquivalence where
  faithful := ⟨fun {s s' m m'} h => hom_ext fun x => by
    have key : ∀ m : s ⟶ s', m.app x = inv (s.map (i x)) ≫ (P.step (i x)).map (m.app o) ≫
        s'.map (i x) := fun m => by rw [IsIso.eq_inv_comp]; exact m.nat _
    rw [key m, key m']
    exact congrArg (fun k => inv _ ≫ (P.step (i x)).map k ≫ _) h⟩
  full := ⟨fun {s s'} m => ⟨extend i hi m, by
    have key : ∀ m : s.obj o ⟶ s'.obj o, inv (s.map (𝟙 o)) ≫ (P.step (𝟙 o)).map m ≫
        s'.map (𝟙 o) = m := fun m => by
      rw [map_id, map_id, Functor.congr_hom (P.step_id _)]
      simp
    refine Eq.trans ?_ (key m)
    change inv (s.map (i o)) ≫ (P.step (i o)).map m ≫ s'.map (i o) = _
    rw [hi₀]; rfl⟩⟩
  essSurj := ⟨fun d => ⟨const i hi d, ⟨eqToIso ((congrArg (fun f => (P.step f).obj d) hi₀).trans
    (congrArg (fun F : P.Fib o ⥤ P.Fib o => F.obj d) (P.step_id o)))⟩⟩⟩

end First

/-! ## Reindexing -/

/-- Reindexing along a functor. -/
def comap (T : J' ⥤ J) : Sec P ⥤ Sec (P.comap T) where
  obj s := ⟨fun x => s.obj (T.obj x), fun f => s.map (T.map f), fun f g =>
    s.map_comp (T.map_comp f g).symm⟩
  map m := mkHom (P := P.comap T) (fun x => m.app (T.obj x)) fun f => m.nat (T.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem comap_heq {T T' : J' ⥤ J} (h : T = T') (s : Sec P) :
    HEq ((comap T).obj s) ((comap T').obj s) := by
  subst h; rfl

/-- Reindexing along an isomorphism loses nothing. -/
theorem comap_full (T : J' ⥤ J) (T' : J ⥤ J') (h : ∀ x, T.obj (T'.obj x) = x)
    (h' : ∀ {x y : J} (f : x ⟶ y), HEq (T.map (T'.map f)) f) (h'' : ∀ x, T'.obj (T.obj x) = x) :
    (comap (P := P) T).Full where
  map_surjective {s s'} m := by
    have key : ∀ x, ∃ k : s.obj x ⟶ s'.obj x, HEq k (m.app (T'.obj x)) := fun x => by
      have e := h x
      generalize T'.obj x = z at e ⊢
      subst e
      exact ⟨m.app z, HEq.rfl⟩
    choose k hk using key
    refine ⟨mkHom k fun {x y} f => ?_, hom_ext fun z => ?_⟩
    · have ex := h x
      have ey := h y
      have ef := h' f
      have kx := hk x
      have ky := hk y
      generalize k x = kx' at kx
      generalize k y = ky' at ky
      generalize T'.map f = g at ef
      generalize T'.obj x = x' at *
      generalize T'.obj y = y' at *
      subst ex ey
      obtain rfl := eq_of_heq ef
      obtain rfl := eq_of_heq kx
      obtain rfl := eq_of_heq ky
      exact m.nat g
    · exact eq_of_heq ((hk (T.obj z)).trans (by rw [h'' z]))

theorem comap_faithful (T : J' ⥤ J) (h : ∀ x, ∃ y, T.obj y = x) :
    (comap (P := P) T).Faithful where
  map_injective e := hom_ext fun x => by
    obtain ⟨y, rfl⟩ := h x
    exact congrArg (fun k => Hom.app k y) e

end Sec

/-! ## Maps of systems -/

/-- A functor for each object of `J`, strictly compatible with restriction. -/
structure Mor (P : Sys.{v, w} J) (Q : Sys.{v', w'} J) where
  /-- The functors. -/
  app : ∀ x, P.Fib x ⥤ Q.Fib x
  /-- They are compatible with restriction. -/
  nat : ∀ {x y : J} (f : x ⟶ y), P.step f ⋙ app y = app x ⋙ Q.step f

variable {Q : Sys.{v', w'} J}

theorem Mor.nat_obj (E : Mor P Q) (f : x ⟶ y) (d : P.Fib x) :
    (E.app y).obj ((P.step f).obj d) = (Q.step f).obj ((E.app x).obj d) :=
  congrArg (fun F : P.Fib x ⥤ Q.Fib y => F.obj d) (E.nat f)

theorem Mor.nat_map (E : Mor P Q) (f : x ⟶ y) {d d' : P.Fib x} (m : d ⟶ d') :
    (E.app y).map ((P.step f).map m) = eqToHom (E.nat_obj f d) ≫
      (Q.step f).map ((E.app x).map m) ≫ eqToHom (E.nat_obj f d').symm :=
  Functor.congr_hom (E.nat f) m

namespace Sec

/-- **Maps of systems act on families.** -/
def push (E : Mor P Q) : Sec P ⥤ Sec Q where
  obj s := ⟨fun x => (E.app x).obj (s.obj x), fun {x y} f =>
      eqToHom (E.nat_obj f _).symm ≫ (E.app y).map (s.map f), fun {x y z} f g => by
    rw [s.comp f g]
    simp only [Functor.map_comp, eqToHom_map, E.nat_map g]
    simp⟩
  map {s s'} m := mkHom (fun x => (E.app x).map (m.app x)) fun {x y} f => by
    change (eqToHom _ ≫ (E.app y).map (s.map f)) ≫ (E.app y).map _ = _ ≫ eqToHom _ ≫
      (E.app y).map (s'.map f)
    rw [Category.assoc, ← Functor.map_comp, m.nat, Functor.map_comp, E.nat_map]
    simp
  map_id _ := hom_ext fun _ => (E.app _).map_id _
  map_comp _ _ := hom_ext fun _ => (E.app _).map_comp _ _

theorem push_faithful (E : Mor P Q) (h : ∀ x, (E.app x).Faithful) : (push E).Faithful where
  map_injective e := hom_ext fun x => (h x).map_injective
    (congrArg (fun k => Hom.app k x) e)

theorem push_full (E : Mor P Q) (h : ∀ x, (E.app x).Faithful) (h' : ∀ x, (E.app x).Full) :
    (push E).Full where
  map_surjective {s s'} m := by
    have k : ∀ x, (E.app x).map ((E.app x).preimage (m.app x)) = m.app x := fun x =>
      Functor.map_preimage _ _
    refine ⟨mkHom (fun x => (E.app x).preimage (m.app x)) fun {x y} f =>
      (E.app y).map_injective ?_, hom_ext k⟩
    have n : (eqToHom (E.nat_obj f _).symm ≫ (E.app y).map (s.map f)) ≫ m.app y =
      (Q.step f).map (m.app x) ≫ eqToHom (E.nat_obj f _).symm ≫ (E.app y).map (s'.map f) := m.nat f
    rw [Functor.map_comp, Functor.map_comp, E.nat_map, k, k, Category.assoc, Category.assoc]
    exact cancel_start _ n
where
  cancel_start {C : Type v'} [Category.{w'} C] {a b c d : C} (h : a = b) {f : a ⟶ c} {g : c ⟶ d}
      {k : b ⟶ d} (e : (eqToHom h.symm ≫ f) ≫ g = k) : f ≫ g = eqToHom h ≫ k := by
    subst h; simpa using e

section Lift

variable (E : Mor P Q) [∀ x, (E.app x).IsEquivalence]

/-- The arrow from the image of the lifted object. -/
noncomputable def liftArr (s : Sec Q) (x : J) :
    (E.app x).obj ((E.app x).objPreimage (s.obj x)) ⟶ s.obj x :=
  ((E.app x).objObjPreimageIso (s.obj x)).hom

/-- **Families lift along pointwise equivalences.**  The lift at an object of `J` depends only on
what the family is there. -/
noncomputable def lift (s : Sec Q) : Sec P where
  obj x := (E.app x).objPreimage (s.obj x)
  map {x y} f := (E.app y).preimage (eqToHom (E.nat_obj f _) ≫ (Q.step f).map (liftArr E s x) ≫
    s.map f ≫ inv (liftArr E s y))
  comp {x y z} f g := (E.app z).map_injective (by
    simp only [Functor.map_comp, Functor.map_preimage, eqToHom_map, E.nat_map g, s.comp f g,
      Q.step_map (rfl : f ≫ g = _) (liftArr E s x), Functor.map_inv]
    simp)

theorem lift_map (s : Sec Q) (f : x ⟶ y) : (E.app y).map ((lift E s).map f) ≫ liftArr E s y =
    eqToHom (E.nat_obj f _) ≫ (Q.step f).map (liftArr E s x) ≫ s.map f := by
  have h : (E.app y).map ((lift E s).map f) = eqToHom (E.nat_obj f _) ≫
    (Q.step f).map (liftArr E s x) ≫ s.map f ≫ inv (liftArr E s y) := Functor.map_preimage _ _
  exact (congrArg (· ≫ liftArr E s y) h).trans (cancel_end _ _ _ _)
where
  cancel_end {C : Type v'} [Category.{w'} C] {a b c d e : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d)
      (t : e ⟶ d) [IsIso t] : (p ≫ q ≫ r ≫ inv t) ≫ t = p ≫ q ≫ r := by simp

/-- The arrow from the image of the lift to the family. -/
noncomputable def liftTo (s : Sec Q) : (push E).obj (lift E s) ⟶ s :=
  mkHom (liftArr E s) fun {x y} f => by
    refine (Category.assoc _ _ _).trans ((congrArg _ (lift_map E s f)).trans
      (eqToHom_cancel _ _ _))
where
  eqToHom_cancel {C : Type v'} [Category.{w'} C] {a b c : C} (h : a = b) (h' : b = a) (k : a ⟶ c) :
      eqToHom h ≫ eqToHom h' ≫ k = k := by simp

end Lift

end Sec

end Sys

end ComputationalPaths.DependentPath
