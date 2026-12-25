/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Model
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Small.Basic

/-!
# The groupoid of sets

The groupoid model reads a universe of sets as the groupoid whose points are the types
in `Type u` and whose arrows are bijections.

* `SetAr`, `setGpd`: this groupoid.
* `SetPt`, `SetPt.act`: a set with an element, and how a bijection moves it.
* `copyOf P`: a set in `Type u` with one element for each value that satisfies `P`, if
  there are few enough of them.  `enc` and `dec` go to it and back.
* `copyAr`: the bijection between two such sets that a one to one relation gives.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u w

/-- A bijection between two types, with its ends. -/
structure SetAr : Type (u + 1) where
  /-- Where it starts. -/
  src : Type u
  /-- Where it ends. -/
  tgt : Type u
  /-- The bijection. -/
  map : src ≃ tgt

namespace SetAr

/-- The composite of two bijections. -/
def mul (p q : SetAr.{u}) (h : p.tgt = q.src) : SetAr.{u} :=
  ⟨p.src, q.tgt, (p.map.trans (Equiv.cast h)).trans q.map⟩

theorem mul_mk {X Y Z : Type u} (e : X ≃ Y) (f : Y ≃ Z) (h : Y = Y) :
    mul ⟨X, Y, e⟩ ⟨Y, Z, f⟩ h = ⟨X, Z, e.trans f⟩ := rfl

end SetAr

/-- The groupoid of sets and bijections. -/
def setGpd : Gpd.{u + 1} where
  Ob := Type u
  Ar := SetAr.{u}
  src := SetAr.src
  tgt := SetAr.tgt
  one X := ⟨X, X, Equiv.refl X⟩
  inv p := ⟨p.tgt, p.src, p.map.symm⟩
  mul := SetAr.mul
  src_one _ := rfl
  tgt_one _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  one_mul := by
    rintro Z ⟨X, Y, e⟩ h
    have k : Z = X := h
    subst k; rfl
  mul_one := by
    rintro ⟨X, Y, e⟩ Z h
    have k : Y = Z := h
    subst k; rfl
  mul_inv := by
    rintro ⟨X, Y, e⟩ _
    exact congrArg (SetAr.mk X X) (Equiv.self_trans_symm e)
  inv_mul := by
    rintro ⟨X, Y, e⟩ _
    exact congrArg (SetAr.mk Y Y) (Equiv.symm_trans_self e)
  assoc := by
    rintro ⟨X, Y, e⟩ ⟨Y', Z, f⟩ ⟨Z', W, g⟩ h h' _ _
    have k : Y = Y' := h
    have k' : Z = Z' := h'
    subst k k'; rfl

/-- A set with an element. -/
structure SetPt : Type (u + 1) where
  /-- The set. -/
  set : Type u
  /-- The element. -/
  pt : set

namespace SetPt

open Classical in
/-- A bijection moves the elements of the set where it starts. -/
noncomputable def act (p : SetAr.{u}) (x : SetPt.{u}) : SetPt.{u} :=
  if h : x.set = p.src then ⟨p.tgt, p.map (h ▸ x.pt)⟩ else x

theorem act_mk {X Y : Type u} (e : X ≃ Y) (x : X) : act ⟨X, Y, e⟩ ⟨X, x⟩ = ⟨Y, e x⟩ := dif_pos rfl

theorem act_set {p : SetAr.{u}} {x : SetPt.{u}} (h : x.set = p.src) : (act p x).set = p.tgt := by
  obtain ⟨X, x⟩ := x; cases h; rw [act_mk]

theorem act_one (x : SetPt.{u}) : act (setGpd.one x.set) x = x := act_mk _ _

theorem act_mul {p q : SetAr.{u}} {x : SetPt.{u}} (h : p.tgt = q.src) (hx : x.set = p.src) :
    act (setGpd.mul p q h) x = act q (act p x) := by
  obtain ⟨X, x⟩ := x
  obtain ⟨_, Y, e⟩ := p
  obtain ⟨_, Z, f⟩ := q
  cases h; cases hx
  rw [act_mk, act_mk]; exact act_mk _ _

theorem mk_inj {X : Type u} {x y : X} (h : SetPt.mk X x = ⟨X, y⟩) : x = y := by
  cases h; rfl

theorem _root_.ComputationalPaths.DependentPath.SetAr.ext_act {p q : SetAr.{u}}
    (h : p.src = q.src) (h' : p.tgt = q.tgt) (e : ∀ x : SetPt.{u}, x.set = p.src →
      act p x = act q x) : p = q := by
  obtain ⟨X, Y, e₁⟩ := p
  obtain ⟨_, _, e₂⟩ := q
  cases h; cases h'
  refine congrArg (SetAr.mk X Y) (Equiv.ext fun x => ?_)
  have := e ⟨X, x⟩ rfl
  rw [act_mk, act_mk] at this
  exact mk_inj this

end SetPt

/-! ## Copies in `Type u` -/

section Copy

variable {α : Type w}

open Classical in
/-- A copy in `Type u` of the values that satisfy `P`, if there are few enough. -/
noncomputable def copyOf (P : α → Prop) : Type u :=
  if h : Small.{u} {x // P x} then @Shrink _ h else PUnit

theorem copyOf_equiv {P : α → Prop} (h : Small.{u} {x // P x}) :
    Nonempty ({x // P x} ≃ copyOf.{u} P) := by
  rw [copyOf, dif_pos h]; exact ⟨equivShrink _⟩

open Classical in
/-- The element of the copy for a value. -/
noncomputable def enc (P : α → Prop) (x : α) : SetPt.{u} :=
  if h : Small.{u} {x // P x} ∧ P x then ⟨copyOf P, (copyOf_equiv h.1).some ⟨x, h.2⟩⟩
  else ⟨PUnit, ⟨⟩⟩

open Classical in
/-- The value for an element of the copy, and `d` for all other elements. -/
noncomputable def dec (P : α → Prop) (d : α) (s : SetPt.{u}) : α :=
  if h : Small.{u} {x // P x} ∧ s.set = copyOf.{u} P then
    ((copyOf_equiv h.1).some.symm (cast h.2 s.pt)).1
  else d

variable {P Q : α → Prop} {d d' : α}

theorem enc_set (h : Small.{u} {x // P x}) {x : α} (hx : P x) :
    (enc.{u} P x).set = copyOf.{u} P := by rw [enc, dif_pos ⟨h, hx⟩]

theorem dec_mem (h : Small.{u} {x // P x}) {s : SetPt.{u}} (hs : s.set = copyOf.{u} P) :
    P (dec P d s) := by rw [dec, dif_pos ⟨h, hs⟩]; exact Subtype.property _

theorem dec_enc (h : Small.{u} {x // P x}) {x : α} (hx : P x) : dec P d (enc.{u} P x) = x := by
  rw [enc, dif_pos ⟨h, hx⟩, dec, dif_pos ⟨h, rfl⟩]
  exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)

theorem enc_dec (h : Small.{u} {x // P x}) {s : SetPt.{u}} (hs : s.set = copyOf.{u} P) :
    enc.{u} P (dec P d s) = s := by
  obtain ⟨X, x⟩ := s
  obtain rfl : X = copyOf P := hs
  rw [enc, dif_pos ⟨h, dec_mem h rfl⟩]
  refine congrArg (SetPt.mk _) ?_
  have : (⟨dec P d ⟨copyOf P, x⟩, dec_mem h rfl⟩ : {x // P x}) =
      (copyOf_equiv h).some.symm x := Subtype.ext (by
        change dec P d ⟨copyOf P, x⟩ = _; rw [dec, dif_pos ⟨h, rfl⟩]; rfl)
  rw [this]; exact Equiv.apply_symm_apply _ _

/-- The relation `R` is one to one between the values of `P` and those of `Q`. -/
structure OneToOne (P Q : α → Prop) (R : α → α → Prop) : Prop where
  right : ∀ {x}, P x → ∃ y, Q y ∧ R x y
  left : ∀ {y}, Q y → ∃ x, P x ∧ R x y
  unique : ∀ {x y z}, P x → Q y → Q z → R x y → R x z → y = z
  unique' : ∀ {x y z}, P x → P y → Q z → R x z → R y z → x = y

instance : Nonempty SetAr.{u} := ⟨⟨PUnit, PUnit, Equiv.refl _⟩⟩

/-- What a bijection between the copies does if it follows `R`. -/
def Follows (P Q : α → Prop) (d d' : α) (R : α → α → Prop) (p : SetAr.{u}) : Prop :=
  p.src = copyOf P ∧ p.tgt = copyOf Q ∧
    ∀ s : SetPt.{u}, s.set = copyOf P → R (dec P d s) (dec Q d' (s.act p))

/-- The bijection between the copies that follows the relation `R`. -/
noncomputable def copyAr (P Q : α → Prop) (d d' : α) (R : α → α → Prop) : SetAr.{u} :=
  Classical.epsilon (Follows P Q d d' R)

variable {R : α → α → Prop}

theorem copyAr_spec (h : Small.{u} {x // P x}) (h' : Small.{u} {x // Q x})
    (o : OneToOne P Q R) : Follows P Q d d' R (copyAr.{u} P Q d d' R) := by
  refine Classical.epsilon_spec (p := Follows P Q d d' R) ?_
  let f : {x // P x} → {x // Q x} := fun x => ⟨_, (o.right x.2).choose_spec.1⟩
  have hf : ∀ x, R x.1 (f x).1 := fun x => (o.right x.2).choose_spec.2
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (o.unique' x.2 y.2 (f x).2 (hf x) (e ▸ hf y))
    · intro y
      obtain ⟨x, hx, k⟩ := o.left y.2
      exact ⟨⟨x, hx⟩, Subtype.ext (o.unique hx (f _).2 y.2 (hf ⟨x, hx⟩) k)⟩
  let e := (copyOf_equiv h).some.symm.trans ((Equiv.ofBijective f bij).trans
    (copyOf_equiv h').some)
  refine ⟨⟨_, _, e⟩, rfl, rfl, ?_⟩
  rintro ⟨X, x⟩ hs
  obtain rfl : X = copyOf P := hs
  have k : e x = (copyOf_equiv h').some (f ((copyOf_equiv h).some.symm x)) := rfl
  rw [SetPt.act_mk, dec, dif_pos ⟨h, rfl⟩, dec, dif_pos ⟨h', rfl⟩, k]
  simp only [cast_eq, Equiv.symm_apply_apply]
  exact hf _

theorem Follows.eq (h : Small.{u} {x // P x}) (h' : Small.{u} {x // Q x})
    (o : OneToOne P Q R) {p q : SetAr.{u}} (hp : Follows P Q d d' R p)
    (hq : Follows P Q d d' R q) : p = q := by
  refine SetAr.ext_act (hp.1.trans hq.1.symm) (hp.2.1.trans hq.2.1.symm) fun s hs => ?_
  have k := (SetPt.act_set hs).trans hp.2.1
  have k' := (SetPt.act_set (hs.trans (hp.1.trans hq.1.symm))).trans hq.2.1
  have hs := hs.trans hp.1
  rw [← enc_dec (d := d') h' k, ← enc_dec (d := d') h' k']
  exact congrArg _ (o.unique (dec_mem h hs) (dec_mem h' k) (dec_mem h' k') (hp.2.2 s hs)
    (hq.2.2 s hs))

/-- The bijection sends the copy of a value to the copy of the related value. -/
theorem Follows.act_enc (h : Small.{u} {x // P x}) (h' : Small.{u} {x // Q x})
    (o : OneToOne P Q R) {p : SetAr.{u}} (hp : Follows P Q d d' R p) {x y : α} (hx : P x)
    (hy : Q y) (hxy : R x y) : (enc.{u} P x).act p = enc.{u} Q y := by
  have hs := enc_set.{u} h hx
  have k := (SetPt.act_set (hs.trans hp.1.symm)).trans hp.2.1
  rw [← enc_dec (d := d') h' k]
  have := hp.2.2 _ hs
  rw [dec_enc h hx] at this
  exact congrArg _ (o.unique hx (dec_mem h' k) hy this hxy)

end Copy

end ComputationalPaths.DependentPath
