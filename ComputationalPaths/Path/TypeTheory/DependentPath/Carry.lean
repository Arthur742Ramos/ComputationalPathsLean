/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Links

/-!
# Carrying values along paths and links

The values of path induction and of pairs are made in two kinds of steps.

* `Carry h hp hp' T u x y`: lift the value `x` of `u[b, p]` to the path, and restrict the lift to
  another end `(b', p')`.
* `Ext E e t x y`: extend the value `x` from one side of the code `E` to both.

Both steps have exactly one result, commute with maps of stages (`Carry.res`, `Ext.res`), and are
bijective on links (`Carry.full`, `Carry.faithful`, `Ext.full`, `Ext.faithful`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## Extension to both sides -/

/-- `y` is the value `x` of `t`, extended from the side `e` of the code `E` to both sides. -/
structure Ext (E : Code c.sq) (e : Bool) (t : Tm S) (x : Value c) (y : Value c.sq) : Prop where
  /-- The extension is right. -/
  right : E.Rt _ (.id _) t y
  /-- It extends `x`. -/
  side : y.res (c.side e) = x
  /-- Its data are constant. -/
  flat : y.Flat

namespace Ext

variable {E : Code c.sq} {e : Bool} {t : Tm S} {x : Value c} {y y' : Value c.sq}

theorem «exists» (hE : E.Nice) (h : (E.res (c.side e)).Rt _ (.id _) t x) : ∃ y, Ext E e t x y := by
  obtain ⟨y, r, s, d⟩ := hE.ext e h; exact ⟨y, r, s, d⟩

theorem unique (hE : E.Nice) (H : Ext E e t x y) (H' : Ext E e t x y') : y = y' :=
  hE.ext_unique e H.right H'.right H.flat H'.flat (H.side.trans H'.side.symm)

/-- The extension from the other side is the same value. -/
theorem other (H : Ext E e t x y) (i : Bool) : Ext E i t (y.res (c.side i)) y :=
  ⟨H.right, rfl, H.flat⟩

theorem res (hE : E.Nice) (H : Ext E e t x y) (ρ : Map c' c) :
    Ext (E.res ρ.sq) e (t.subst ρ.sub) (x.res ρ) (y.res ρ.sq) :=
  ⟨hE.good.res_right H.right ρ.sq, by rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.side],
    H.flat.res_sq ρ⟩

/-- **Every link between extended values comes from a link.** -/
theorem full {E : Code c.sq.sq} (hE : E.Nice) {x : Bool → Value c} {y : Bool → Value c.sq}
    (H : ∀ i, Ext (E.res (c.first i)) e t (x i) (y i)) {r : Value c.sq}
    (hr : (E.res (c.sq.side !e)).Rt _ (.id _) t r)
    (h : ∀ i, r.res (c.side i) = (y i).res (c.side !e)) :
    ∃ z Z, Ext E e t z Z ∧ Z.res (c.sq.side !e) = r ∧ (∀ i, Z.res (c.first i) = y i) ∧
      ∀ i, z.res (c.side i) = x i := by
  obtain ⟨Z, HZ⟩ := Ext.exists hE hr
  have hZ : ∀ i, Z.res (c.first i) = y i := fun i => by
    have K := HZ.res hE (c.side i)
    rw [h, Stage.sub_side, Exp.subst_var] at K
    exact K.unique (hE.res _) ((H i).other _)
  refine ⟨_, Z, HZ.other e, HZ.side, hZ, fun i => ?_⟩
  rw [← (H i).side, ← hZ i, Value.res_res, Value.res_res]
  exact congrArg Z.res (Stage.side_comp (c.side i) e).symm

/-- Links with the same extended link are equal. -/
theorem faithful {E : Code c.sq.sq} (hE : E.Nice) {z z' : Value c.sq} {Z Z' : Value c.sq.sq}
    (H : Ext E e t z Z) (H' : Ext E e t z' Z')
    (h : Z.res (c.sq.side !e) = Z'.res (c.sq.side !e)) : z = z' ∧ Z = Z' := by
  have K := H'.other (!e)
  rw [← h] at K
  obtain rfl := (H.other (!e)).unique hE K
  exact ⟨H.side.symm.trans H'.side, rfl⟩

end Ext

/-! ## Carrying a value to another end of a path -/

section Path

variable {A : Ty S} {a b p b' p' u : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))
  (hp' : c.world.Has p' (.id A a b'))

/-- `y` is the value `x` of `u[b, p]`, carried to `u[b', p']`: the restriction of the lift of
`x`. -/
def Carry (T : Code (c.path h)) (u : Tm S) (x y : Value c) : Prop :=
  ∃ Y κ, IsLift h hp T (T.atEnd hp) u x Y κ ∧ Y.res (c.at h hp') = y

variable {h hp hp'} {T : Code (c.path h)} {x y : Value c} (hT : T.Nice)
include hT

/-- A lift is unique. -/
theorem IsLift.unique {Y Y' : Value (c.path h)} {κ κ' : Value c.sq}
    (H : IsLift h hp T (T.atEnd hp) u x Y κ) (H' : IsLift h hp T (T.atEnd hp) u x Y' κ') :
    Y = Y' ∧ κ = κ' :=
  hT.lift_unique h hp H H'

namespace Carry

theorem «exists» (hu : (c.path h).world.Has u T.ty)
    (hx : (T.res (c.at h hp)).Rt _ (.id _) (u.subst (inst₂ b p)) x) :
    ∃ y, Carry h hp hp' T u x y ∧ (T.res (c.at h hp')).Rt _ (.id _) (u.subst (inst₂ b' p')) y := by
  obtain ⟨Y, κ, H⟩ := hT.lift h hp hu hx
  exact ⟨_, ⟨Y, κ, H, rfl⟩, hT.good.res_right H.right (c.at h hp')⟩

theorem unique {y' : Value c} (H : Carry h hp hp' T u x y) (H' : Carry h hp hp' T u x y') :
    y = y' := by
  obtain ⟨Y, κ, H, rfl⟩ := H
  obtain ⟨Y', κ', H', rfl⟩ := H'
  rw [(H.unique hT H').1]

theorem _root_.ComputationalPaths.DependentPath.IsLift.res' {Y : Value (c.path h)} {κ : Value c.sq}
    (H : IsLift h hp T (T.atEnd hp) u x Y κ) (ρ : Map c' c) :
    IsLift (h.sub ρ.map) (hp.sub' ρ.map) (T.res (Stage.over h ρ))
      ((T.res (Stage.over h ρ)).atEnd (hp.sub' ρ.map)) (u.subst (lift (lift ρ.sub))) (x.res ρ)
      (Y.res (Stage.over h ρ)) (κ.res ρ.sq) := by
  rw [← Code.atEnd_res]; exact H.res hT.good (hT.good.res _) ρ

/-- Restriction of a lift, with other names for the results of the substitution. -/
theorem _root_.ComputationalPaths.DependentPath.IsLift.res_of {Y : Value (c.path h)}
    {κ : Value c.sq} (H : IsLift h hp T (T.atEnd hp) u x Y κ) (ρ : Map c' c) {A₁ : Ty S}
    {a₁ b₁ p₁ u₁ : Tm S} (eA : A.subst ρ.sub = A₁) (ea : a.subst ρ.sub = a₁)
    (eb : b.subst ρ.sub = b₁) (ep : p.subst ρ.sub = p₁) (eu : u.subst (lift (lift ρ.sub)) = u₁)
    (h₁ : c'.world.Has a₁ A₁) (hp₁ : c'.world.Has p₁ (.id A₁ a₁ b₁))
    (m : Map (c'.path h₁) (c.path h))
    (hm : m.sub = lift (lift ρ.sub)) (hm' : m.fn = ρ.fn) :
    IsLift h₁ hp₁ (T.res m) ((T.res m).atEnd hp₁) u₁ (x.res ρ) (Y.res m) (κ.res ρ.sq) := by
  subst eA ea eb ep eu
  obtain rfl : m = Stage.over h ρ :=
    Map.ext (World.Hom.ext (hm.trans (Stage.over_sub h ρ).symm)) hm'
  exact H.res' hT ρ

theorem res (H : Carry h hp hp' T u x y) (ρ : Map c' c) :
    Carry (h.sub ρ.map) (hp.sub' ρ.map) (hp'.sub' ρ.map) (T.res (Stage.over h ρ))
      (u.subst (lift (lift ρ.sub))) (x.res ρ) (y.res ρ) := by
  obtain ⟨Y, κ, H, rfl⟩ := H
  exact ⟨_, _, H.res' hT ρ, by rw [Value.res_res, Value.res_res, Stage.over_at]⟩

end Carry

end Path

section Path

variable {A : Ty S} {a b p b' p' u : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}
  {hp' : c.world.Has p' (.id A a b')} {E : Code (c.path h).sq} (hE : E.Nice)
include hE

/-- The sides of a lift are the lifts of the sides. -/
theorem _root_.ComputationalPaths.DependentPath.IsLift.side {z : Value c.sq}
    {Z : Value (c.path h).sq} {K : Value c.sq.sq}
    (H : IsLift (c := c.sq) h hp E (Code.atEnd (c := c.sq) (h := h) E hp) u z Z K) (i : Bool) :
    IsLift h hp (E.res ((c.path h).side i)) ((E.res ((c.path h).side i)).atEnd hp) u
      (z.res (c.side i)) (Z.res ((c.path h).side i)) (K.res (c.first i)) :=
  IsLift.res_of (c := c.sq) hE H (c.side i) (Exp.subst_var _) (Exp.subst_var _) (Exp.subst_var _)
    (Exp.subst_var _) (by rw [Stage.sub_side, lift_var, lift_var, Exp.subst_var]) h hp
    ((c.path h).side i) (show .var = lift (lift .var) by rw [lift_var, lift_var]) rfl

/-- **Every link between carried values comes from a link.** -/
theorem Carry.full {x y : Bool → Value c}
    (H : ∀ i, Carry h hp hp' (E.res ((c.path h).side i)) u (x i) (y i)) {r : Value c.sq}
    (hu : (c.path h).world.Has u E.ty)
    (hr : (E.res (c.at h hp').sq).Rt _ (.id _) (u.subst (inst₂ b' p')) r)
    (e : ∀ i, r.res (c.side i) = y i) :
    ∃ z, Carry (c := c.sq) h hp hp' E u z r ∧
      (E.res (c.at h hp).sq).Rt _ (.id _) (u.subst (inst₂ b p)) z ∧
        ∀ i, z.res (c.side i) = x i := by
  choose Y κ HL hy using H
  obtain ⟨Z, hZ, z₀, z₁, e'⟩ := hE.full_link h hp' (HL false).rt (HL true).rt hr
    ((e false).trans (hy false).symm) ((e true).trans (hy true).symm)
  have hz : ∀ i, Z.res ((c.path h).side i) = Y i := by rintro (_ | _) <;> assumption
  -- the square between the lifts at `(b, p)` and the given values
  obtain ⟨K, hK, k₀, k⟩ := ((hE.res (c.at h hp).sq).res c.sq.pr).box₂ false
    (w := Z.res (c.at h hp).sq) (z := κ) (t := u.subst (inst₂ b p))
    ((hE.good.res_right hZ (c.at h hp).sq).cast (by rw [Code.pr_side]))
    (fun i => (HL i).link.cast (by
      simp only [Code.res_res, Code.atEnd]
      exact congrArg E.res (Map.ext (World.Hom.comp_id _) rfl)))
    fun i => by
      rw [(HL i).start, ← hz i, Value.res_res, Value.res_res, Stage.side_comp]
  have hz' : ∀ i, (K.res (c.sq.side true)).res (c.side i) = x i := fun i => by
    rw [← (HL i).end, ← k i, Value.res_res, Value.res_res]
    exact congrArg K.res (Stage.side_comp (c.side i) true).symm
  have r₁ : (E.res (c.at h hp).sq).Rt _ (.id _) (u.subst (inst₂ b p)) (K.res (c.sq.side true)) :=
    (((hE.res _).res _).good.res_var hK (ρ := c.sq.side true) rfl).cast (by rw [Code.pr_side])
  obtain ⟨Z', K', H'⟩ := Code.Nice.lift (c := c.sq) h hp hE hu r₁
  have hs : ∀ i, Z'.res ((c.path h).side i) = Y i ∧ K'.res (c.first i) = κ i := fun i => by
    have := H'.side hE i
    rw [hz' i] at this
    exact this.unique (hE.res _) (HL i)
  obtain rfl : K' = K := ((hE.res (c.at h hp).sq).res c.sq.pr).box_ext₂ true
    (H'.link.cast (by simp only [Code.res_res, Code.atEnd]; rfl)) hK H'.end fun i => (hs i).2.trans
      (k i).symm
  obtain rfl : Z' = Z := hE.link_ext h hp H'.rt hZ (H'.start.symm.trans k₀) fun i =>
    (hs i).1.trans (hz i).symm
  exact ⟨_, ⟨Z', K', H', e'⟩, r₁, hz'⟩

/-- **Links with the same sides and the same carried link are equal.** -/
theorem Carry.faithful {z z' r : Value c.sq} (H : Carry (c := c.sq) h hp hp' E u z r)
    (H' : Carry (c := c.sq) h hp hp' E u z' r)
    (e : ∀ i, z.res (c.side i) = z'.res (c.side i)) : z = z' := by
  obtain ⟨Z, K, HL, er⟩ := H
  obtain ⟨Z', K', HL', er'⟩ := H'
  have hs : ∀ i, Z.res ((c.path h).side i) = Z'.res ((c.path h).side i) ∧
      K.res (c.first i) = K'.res (c.first i) := fun i => by
    have := HL.side hE i
    rw [e i] at this
    exact this.unique (hE.res _) (HL'.side hE i)
  obtain rfl : Z = Z' := hE.link_ext h hp' HL.rt HL'.rt (er.trans er'.symm) fun i => (hs i).1
  obtain rfl : K = K' := (hE.res _).box_ext₂ false HL.link HL'.link (HL.start.trans HL'.start.symm)
    fun i => (hs i).2
  exact HL.end.symm.trans HL'.end

end Path

end ComputationalPaths.DependentPath
