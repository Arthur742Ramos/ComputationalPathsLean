/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Worlds

/-!
# Paths in a world

The path operations of `Laws.lean` for terms in a world, where a derivation of a path gives the
derivations of its type and ends.

* `Connected.along`: terms over a path are connected at its end if they are at its start.
* `World.more`: the world with one more point.
* `Tm.ap`: a term `k` with one variable, applied to a path.  It respects connection, composition
  and inversion.
* `Square`: a path `q`, sent along `k`, and a path `p` form a square with two given sides.
  Squares can be composed (`Square.trans`) and inverted (`Square.symm`), and
  `Square.of_family` gives one for each family of paths.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A T X Y : Ty S} {a b k m m' m₀ m₁ m₂ p p' q q' s t u v x y z : Tm S}

theorem inst_zero (x : Tm S) : inst x 0 = x := rfl

theorem inst₂_one (x p : Tm S) : inst₂ x p 1 = x := rfl

theorem inst₂_zero (x p : Tm S) : inst₂ x p 0 = p := rfl

namespace World.Has

/-- Weaken to a world with one more end and path. -/
theorem wk₂ (ht : Δ.Has t T) (hu : Δ.Has u X) : (Δ.path hu).Has t.wk.wk T.wk.wk :=
  .wk₂_tm Δ.ok hu.regular.2 hu ht

theorem symm₂ (hp : Δ.Has p (.id A a b)) : Δ.Has (Tm.symm A a b p) (.id A b a) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .symm Δ.ok hA ha hb hp

theorem trans₂ (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b x)) :
    Δ.Has (Tm.trans A a b x p q) (.id A a x) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .trans Δ.ok hA ha hb hq.regular.2.id_inv.2.2 hp hq

end World.Has

/-! ## Connected paths in a world -/

namespace Connected

/-- Terms over a path that are connected at its start are connected at its end. -/
theorem along (hp : Δ.Has p (.id A a b)) (ha : Δ.Has a A := hp.regular.2.id_inv.2.1)
    (hs : (Δ.path ha).Has s T) (ht : (Δ.path ha).Has t T)
    (e : Connected R Δ.ctx (T.subst (inst₂ a (.refl a))) (s.subst (inst₂ a (.refl a)))
      (t.subst (inst₂ a (.refl a)))) :
    Connected R Δ.ctx (T.subst (inst₂ b p)) (s.subst (inst₂ b p)) (t.subst (inst₂ b p)) :=
  (connected_of_base ha hs ht e).sub (Hom.at ha hp)

theorem self (h : Δ.Has t T) : Connected R Δ.ctx T t t := .rfl h.regular.2 h

theorem trans₂ (e : Connected R Δ.ctx (.id A a b) p p')
    (e' : Connected R Δ.ctx (.id A b x) q q') :
    Connected R Δ.ctx (.id A a x) (Tm.trans A a b x p q) (Tm.trans A a b x p' q') := by
  obtain ⟨hA, ha, hb⟩ := e.has.1.regular.2.id_inv
  exact .trans_congr Δ.ok hA ha hb e'.has.1.regular.2.id_inv.2.2 e.has.1 e.has.2 e'.has.1 e'.has.2
    e e'

theorem symm₂ (e : Connected R Δ.ctx (.id A a b) p p') :
    Connected R Δ.ctx (.id A b a) (Tm.symm A a b p) (Tm.symm A a b p') := by
  obtain ⟨hA, ha, hb⟩ := e.has.1.regular.2.id_inv
  exact .symm_congr Δ.ok hA ha hb e.has.1 e.has.2 e

theorem refl_trans₂ (hp : Δ.Has p (.id A a b)) :
    Connected R Δ.ctx (.id A a b) (Tm.trans A a a b (.refl a) p) p :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .refl_trans Δ.ok hA ha hb hp

theorem symm_refl₂ (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id A a a) (Tm.symm A a a (.refl a)) (.refl a) :=
  .symm_refl Δ.ok ha.regular.2 ha

theorem symm_trans₂ (hp : Δ.Has p (.id A a b)) :
    Connected R Δ.ctx (.id A b b) (Tm.trans A b a b (Tm.symm A a b p) p) (.refl b) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .symm_trans Δ.ok hA ha hb hp

theorem trans_refl₂ (hp : Δ.Has p (.id A a b)) :
    Connected R Δ.ctx (.id A a b) (Tm.trans A a b b p (.refl b)) p :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .trans_refl Δ.ok hA ha hb hp

theorem trans_symm₂ (hp : Δ.Has p (.id A a b)) :
    Connected R Δ.ctx (.id A a a) (Tm.trans A a b a p (Tm.symm A a b p)) (.refl a) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .trans_symm Δ.ok hA ha hb hp

theorem assoc₂ (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b x)) (hs : Δ.Has s (.id A x y)) :
    Connected R Δ.ctx (.id A a y) (Tm.trans A a x y (Tm.trans A a b x p q) s)
      (Tm.trans A a b y p (Tm.trans A b x y q s)) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  let ⟨_, hx, hy⟩ := hs.regular.2.id_inv
  .assoc Δ.ok hA ha hb hx hy hp hq hs

end Connected

namespace World

/-- The world with one more point of `A`. -/
def more (Δ : World S R) (hA : Derivable R (ty Δ.ctx A)) : World S R := ⟨A :: Δ.ctx, Δ.ok.cons hA⟩

/-- Forget the point. -/
def Hom.drop (hA : Derivable R (ty Δ.ctx A)) : Hom (Δ.more hA) Δ where
  sub i := .var (i + 1)
  ok i B l := by
    have := Derivable.var (R := R) (Δ.more hA).ok (.succ l)
    rwa [show B.wk = B.subst fun i => .var (i + 1) by rw [Exp.wk, Exp.ren_eq_subst]] at this

theorem subst_drop {k : Kind} (t : Exp S k) (hA : Derivable R (ty Δ.ctx A)) :
    t.subst (Hom.drop hA).sub = t.wk := by
  rw [Exp.wk, Exp.ren_eq_subst]; rfl

theorem Has.more (ht : Δ.Has t T) (hA : Derivable R (ty Δ.ctx A)) : (Δ.more hA).Has t.wk T.wk :=
  Derivable.wk_tm ht (Δ.more hA).ok

theorem more_var (hA : Derivable R (ty Δ.ctx A)) : (Δ.more hA).Has (.var 0) A.wk :=
  .var (Δ.more hA).ok .zero

end World

/-! ## Weakening along a map of worlds -/

theorem back_inst₂ {i : Kind} (t : Exp S i) (h : Δ.Has a A) (b p : Tm S) :
    (t.subst (Hom.back h).sub).subst (inst₂ b p) = t := by
  rw [Hom.subst_back, Exp.wk_wk_inst₂]

theorem back_inst₂_lift {i : Kind} (t : Exp S i) (h : Δ.Has a A) (b p : Tm S) :
    (t.subst (lift (Hom.back h).sub)).subst (lift (inst₂ b p)) = t := by
  rw [Exp.subst_subst, Exp.lift_subst]
  refine (Exp.subst_congr _ ?_).trans t.subst_var
  rintro (_ | i) <;> rfl

theorem back_inst₂_lift₂ {i : Kind} (t : Exp S i) (h : Δ.Has a A) (b p : Tm S) :
    (t.subst (lift (lift (Hom.back h).sub))).subst (lift (lift (inst₂ b p))) = t := by
  rw [Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]
  refine (Exp.subst_congr _ ?_).trans t.subst_var
  rintro (_ | _ | i) <;> rfl

/-- Weakening twice and filling in the first of the two ends is weakening once. -/
theorem back_back_inst₂ {i : Kind} (t : Exp S i) (h : Δ.Has a A) (b p : Tm S) :
    ((t.subst (lift (Hom.back h).sub)).subst (lift (lift (lift (Hom.back h).sub)))).subst
      (lift (inst₂ b p)) = t.subst (lift (Hom.back h).sub) := by
  rw [Exp.subst_subst, Exp.lift_subst, Exp.subst_subst, Exp.lift_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i) <;> rfl

theorem inst_subst₁ {i : Kind} (t : Exp S i) (a : Tm S) (σ : Nat → Tm S) :
    (t.subst (inst a)).subst σ = (t.subst (lift σ)).subst (inst (a.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst (σ i) _).symm

/-- A map of worlds, with one more point. -/
def World.Hom.under (θ : Hom Δ' Δ) (hY : Derivable R (ty Δ.ctx Y))
    (hY' : Derivable R (ty Δ'.ctx (Y.subst θ.sub))) : Hom (Δ'.more hY') (Δ.more hY) :=
  ⟨lift θ.sub, θ.ok.lift (Δ'.more hY').ok⟩

theorem World.Has.at₁ {hY : Derivable R (ty Δ.ctx Y)} (hk : (Δ.more hY).Has k X.wk)
    (hu : Δ.Has u Y) : Δ.Has (k.subst (inst u)) X := by
  have := Derivable.inst_tm Δ.ok hk hu
  rwa [Exp.wk_inst] at this

/-! ## A term applied to a path -/

/-- The path `p` between `u` and `u'`, moved along paths from `u` and `u'` to `w` and `w'`. -/
def Tm.moved (A : Ty S) (w u u' w' c c' p : Tm S) : Tm S :=
  Tm.trans A w u w' (Tm.symm A u w c) (Tm.trans A u u' w' p c')

theorem World.Has.moved {Δ : World S R} {A : Ty S} {w u u' w' c c' p : Tm S}
    (hc : Δ.Has c (.id A u w)) (hc' : Δ.Has c' (.id A u' w')) (hp : Δ.Has p (.id A u u')) :
    Δ.Has (Tm.moved A w u u' w' c c' p) (.id A w w') := hc.symm₂.trans₂ (hp.trans₂ hc')

/-- Apply a term `k` with one variable to a path `q` from `u` to `v`. -/
def Tm.ap (X : Ty S) (k u v q : Tm S) : Tm S := Tm.map X k.wk u v q

theorem Tm.ap_subst (X : Ty S) (k u v q : Tm S) (σ : Nat → Tm S) : (Tm.ap X k u v q).subst σ =
    Tm.ap (X.subst σ) (k.subst (lift σ)) (u.subst σ) (v.subst σ) (q.subst σ) := by
  simp only [Tm.ap, Tm.map_subst, wk_subst_lift]

section Ap

variable {hY : Derivable R (ty Δ.ctx Y)} (hX : Derivable R (ty Δ.ctx X))
  (hk : (Δ.more hY).Has k X.wk)
include hX hk

theorem World.Has.ap₁ (hq : Δ.Has q (.id Y u v)) :
    Δ.Has (Tm.ap X k u v q) (.id X (k.subst (inst u)) (k.subst (inst v))) := by
  obtain ⟨_, hu, hv⟩ := hq.regular.2.id_inv
  have := Derivable.map Δ.ok hY hX hu hv hq (u := k.wk)
    (Derivable.wk_tm hk (Δ.path hu).ok)
  rwa [Exp.wk_inst₂, Exp.wk_inst₂] at this

theorem Connected.ap_refl (hu : Δ.Has u Y) :
    Connected R Δ.ctx (.id X (k.subst (inst u)) (k.subst (inst u))) (Tm.ap X k u u (.refl u))
      (.refl (k.subst (inst u))) := by
  have := Connected.map_refl Δ.ok hY hX hu (u := k.wk) (Derivable.wk_tm hk (Δ.path hu).ok)
  rwa [Exp.wk_inst₂] at this

/-- The laws of `Tm.ap` in the world where the path is a variable. -/
theorem World.Has.ap_over (hb : Δ.Has b T) (hq : (Δ.path hb).Has q
    (.id (Y.subst (Hom.back hb).sub) u v)) :
    (Δ.path hb).Has (Tm.ap (X.subst (Hom.back hb).sub) (k.subst (lift (Hom.back hb).sub)) u v q)
      (.id (X.subst (Hom.back hb).sub) ((k.subst (lift (Hom.back hb).sub)).subst (inst u))
        ((k.subst (lift (Hom.back hb).sub)).subst (inst v))) := by
  have hY' := hY.subStable _ _ (Δ.path hb).ok (Hom.back hb).ok
  exact .ap₁ (hY := hY') (hX.subStable _ _ (Δ.path hb).ok (Hom.back hb).ok)
    (hk.sub' (Hom.under _ hY hY') (wk_subst_lift _ _)) hq

theorem Connected.ap_congr (e : Connected R Δ.ctx (.id Y u v) q q') :
    Connected R Δ.ctx (.id X (k.subst (inst u)) (k.subst (inst v))) (Tm.ap X k u v q)
      (Tm.ap X k u v q') := by
  obtain ⟨r, hr⟩ := e
  have hr : Δ.Has r _ := hr
  have hq : Δ.Has q _ := hr.regular.2.id_inv.2.1
  have h₁ := hq.sub (Hom.back hq)
  have h₂ := Hom.end_ok hq
  rw [← Hom.subst_back _ hq] at h₂
  simp only [Exp.subst] at h₁ h₂
  have := along hr hq (World.Has.ap_over hX hk hq h₁) (World.Has.ap_over hX hk hq h₂) (by
    simp only [Tm.ap_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift, inst₂_one]
    exact self (.ap₁ hX hk hq))
  simpa only [Tm.ap_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift, inst₂_one]
    using this

/-- A term with one variable respects composition. -/
theorem Connected.ap_trans (hq : Δ.Has q (.id Y u v)) (hq' : Δ.Has q' (.id Y v z)) :
    Connected R Δ.ctx (.id X (k.subst (inst u)) (k.subst (inst z)))
      (Tm.ap X k u z (Tm.trans Y u v z q q'))
      (Tm.trans X (k.subst (inst u)) (k.subst (inst v)) (k.subst (inst z)) (Tm.ap X k u v q)
        (Tm.ap X k v z q')) := by
  have hv := hq'.regular.2.id_inv.2.1
  have h₁ := hq.sub (Hom.back hv)
  have h₂ := Hom.path_ok hv
  simp only [← Hom.subst_back _ hv] at h₂
  simp only [Exp.subst] at h₁
  have := along hq' hv (World.Has.ap_over hX hk hv (h₁.trans₂ h₂))
    ((World.Has.ap_over hX hk hv h₁).trans₂ (World.Has.ap_over hX hk hv h₂)) (by
    simp only [Tm.ap_subst, Tm.trans_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift,
      inst₂_one, inst₂_zero]
    have hp := World.Has.ap₁ hX hk hq
    exact (ap_congr hX hk (.trans_refl₂ hq)).then
      ((Connected.trans₂ (.self hp) (.ap_refl hX hk hv)).then (.trans_refl₂ hp)).flip)
  simpa only [Tm.ap_subst, Tm.trans_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift,
      inst₂_one, inst₂_zero] using this

/-- A term with one variable respects inversion. -/
theorem Connected.ap_symm (hq : Δ.Has q (.id Y u v)) :
    Connected R Δ.ctx (.id X (k.subst (inst v)) (k.subst (inst u)))
      (Tm.ap X k v u (Tm.symm Y u v q))
      (Tm.symm X (k.subst (inst u)) (k.subst (inst v)) (Tm.ap X k u v q)) := by
  have hu := hq.regular.2.id_inv.2.1
  have h₂ := Hom.path_ok hu
  simp only [← Hom.subst_back _ hu] at h₂
  have := along hq hu (World.Has.ap_over hX hk hu h₂.symm₂)
    (World.Has.ap_over hX hk hu h₂).symm₂ (by
    simp only [Tm.ap_subst, Tm.symm_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift,
      inst₂_one, inst₂_zero]
    exact ((ap_congr hX hk (.symm_refl₂ hu)).then (.ap_refl hX hk hu)).then
      ((Connected.symm₂ (.ap_refl hX hk hu)).then (.symm_refl₂ (hk.at₁ hu))).flip)
  simpa only [Tm.ap_subst, Tm.symm_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift,
      inst₂_one, inst₂_zero] using this

end Ap

/-! ## Squares -/

/-- The path `q` from `y` to `z`, sent along `k`, and the path `p` from `a` to `b` form a square
with the sides `m` from `k[y]` to `a` and `m'` from `k[z]` to `b`. -/
def Square (Δ : World S R) (X : Ty S) (k y z q a b p m m' : Tm S) : Prop :=
  Connected R Δ.ctx (.id X (k.subst (inst y)) b)
    (Tm.trans X (k.subst (inst y)) (k.subst (inst z)) b (Tm.ap X k y z q) m')
    (Tm.trans X (k.subst (inst y)) a b m p)

namespace Square

variable {hY : Derivable R (ty Δ.ctx Y)} (hX : Derivable R (ty Δ.ctx X))
  (hk : (Δ.more hY).Has k X.wk)
include hX hk

/-- Squares can be put next to each other. -/
theorem trans (hq : Δ.Has q (.id Y y z)) (hq' : Δ.Has q' (.id Y z x)) (hp : Δ.Has p (.id X a b))
    (hp' : Δ.Has p' (.id X b s)) (h₀ : Δ.Has m₀ (.id X (k.subst (inst y)) a))
    (h₁ : Δ.Has m₁ (.id X (k.subst (inst z)) b)) (h₂ : Δ.Has m₂ (.id X (k.subst (inst x)) s))
    (e : Square Δ X k y z q a b p m₀ m₁) (e' : Square Δ X k z x q' b s p' m₁ m₂) :
    Square Δ X k y x (Tm.trans Y y z x q q') a s (Tm.trans X a b s p p') m₀ m₂ := by
  have k₁ := World.Has.ap₁ hX hk hq
  have k₂ := World.Has.ap₁ hX hk hq'
  exact ((Connected.trans₂ (.ap_trans hX hk hq hq') (.self h₂)).then (.assoc₂ k₁ k₂ h₂)).then
    (((Connected.trans₂ (.self k₁) e').then (.flip (.assoc₂ k₁ h₁ hp'))).then
      ((Connected.trans₂ e (.self hp')).then (.assoc₂ h₀ hp hp')))

/-- Squares can be inverted. -/
theorem symm (hq : Δ.Has q (.id Y y z)) (hp : Δ.Has p (.id X a b))
    (h₀ : Δ.Has m₀ (.id X (k.subst (inst y)) a)) (h₁ : Δ.Has m₁ (.id X (k.subst (inst z)) b))
    (e : Square Δ X k y z q a b p m₀ m₁) :
    Square Δ X k z y (Tm.symm Y y z q) b a (Tm.symm X a b p) m₁ m₀ := by
  have k₁ := World.Has.ap₁ hX hk hq
  have k₂ := k₁.symm₂
  have hp' := hp.symm₂
  -- `k(q)⁻¹ ⬝ m₀` and `m₁ ⬝ p⁻¹` are both `k(q)⁻¹ ⬝ ((m₀ ⬝ p) ⬝ p⁻¹)`
  have e₁ := (Connected.trans₂ (.self h₀) (.trans_symm₂ hp)).then (.trans_refl₂ h₀)
  have e₂ := (Connected.assoc₂ h₀ hp hp').then e₁
  have e₃ := (Connected.trans₂ e (.self hp')).then e₂
  have e₄ := Connected.trans₂ (.self k₂) (.flip ((Connected.assoc₂ k₁ h₁ hp').flip.then e₃))
  have e₅ := (Connected.assoc₂ k₂ k₁ (h₁.trans₂ hp')).flip.then
    ((Connected.trans₂ (.symm_trans₂ k₁) (.self (h₁.trans₂ hp'))).then
      (.refl_trans₂ (h₁.trans₂ hp')))
  exact (Connected.trans₂ (.ap_symm hX hk hq) (.self h₀)).then (e₄.then e₅)

/-- **A family of paths gives squares.**  Let `f` and `g` depend on an end and a path to it, and
let `m` be a path from `k[f]` to `g` for each end.  Then each path `p` gives a square. -/
theorem of_family {f g m : Tm S} (hb : Δ.Has b T) (hf : (Δ.path hb).Has f Y.wk.wk)
    (hg : (Δ.path hb).Has g X.wk.wk) (hm : (Δ.path hb).Has m (.id X.wk.wk
      ((k.subst (lift (Hom.back hb).sub)).subst (inst f)) g)) (hp : Δ.Has p (.id T b z)) :
    Square Δ X k (f.subst (inst₂ b (.refl b))) (f.subst (inst₂ z p)) (Tm.map Y f b z p)
      (g.subst (inst₂ b (.refl b))) (g.subst (inst₂ z p)) (Tm.map X g b z p)
      (m.subst (inst₂ b (.refl b))) (m.subst (inst₂ z p)) := by
  have hY' := hY.subStable _ _ (Δ.path hb).ok (Hom.back hb).ok
  have hX' := hX.subStable _ _ (Δ.path hb).ok (Hom.back hb).ok
  have hk' := hk.sub' (Hom.under _ hY hY') (wk_subst_lift _ _)
  have hb' := hb.sub (Hom.back hb)
  have hv := Hom.path_ok hb
  rw [← Hom.subst_back _ hb, ← Hom.subst_back _ hb] at hv
  -- the terms in the world with one more end and path
  let φ := Hom.over hb (Hom.back hb) hb' rfl rfl
  have eφ : φ.sub = lift (lift (Hom.back hb).sub) := Hom.over_sub _ _ _ _ _
  have hf' := hf.sub φ
  have hg' := hg.sub φ
  have hm' := hm.sub φ
  simp only [eφ, Exp.subst, wk_subst_lift, inst_subst₁] at hf' hg' hm'
  have F := Derivable.map (Δ.path hb).ok hb'.regular.2 hY' hb' hv.regular.2.id_inv.2.2 hv hf'
  have G := Derivable.map (Δ.path hb).ok hb'.regular.2 hX' hb' hv.regular.2.id_inv.2.2 hv hg'
  have m₀ := hm'.sub' (Hom.base hb') (T' := .id _ _ _) rfl
  have m₁ := hm'.sub' (Hom.at hb' hv) (T' := .id _ _ _) rfl
  change World.Has _ (Exp.subst _ (inst₂ _ _)) (.id (Exp.subst _ (inst₂ _ _))
    (Exp.subst _ (inst₂ _ _)) (Exp.subst _ (inst₂ _ _))) at m₀ m₁
  simp only [inst_subst₁, back_back_inst₂, Exp.wk_wk_inst₂] at m₀ m₁
  have := Connected.along hp hb ((World.Has.ap₁ hX' hk' F).trans₂ m₁) (m₀.trans₂ G) (by
    simp only [Tm.trans_subst, Tm.ap_subst, Tm.map_subst, Tm.subst_inst₂, inst_subst₁,
      Hom.under, back_inst₂, back_inst₂_lift, back_inst₂_lift₂, Exp.subst, inst₂_one, inst₂_zero]
    have f₀ := Derivable.at_refl Δ.ok hb.regular.2 hb hf
    have n₀ := hm.sub' (Hom.base hb) (T' := .id _ _ _) rfl
    change World.Has _ (Exp.subst _ (inst₂ _ _)) (.id (Exp.subst _ (inst₂ _ _))
      (Exp.subst _ (inst₂ _ _)) (Exp.subst _ (inst₂ _ _))) at n₀
    simp only [inst_subst₁, back_inst₂_lift, Exp.wk_wk_inst₂] at n₀
    exact ((Connected.trans₂ ((Connected.ap_congr hX hk
      (.map_refl Δ.ok hb.regular.2 hY hb hf)).then (.ap_refl hX hk f₀)) (.self n₀)).then
        (.refl_trans₂ n₀)).then ((Connected.trans₂ (.self n₀)
          (.map_refl Δ.ok hb.regular.2 hX hb hg)).then (.trans_refl₂ n₀)).flip)
  simpa only [Square, Tm.trans_subst, Tm.ap_subst, Tm.map_subst, Tm.subst_inst₂, inst_subst₁,
    Hom.under, back_inst₂, back_inst₂_lift, back_inst₂_lift₂, Exp.subst, inst₂_one, inst₂_zero]
    using this

end Square

/-- Two paths that form squares with the same path and the same sides are connected. -/
theorem Square.unique (hp : Δ.Has p (.id X a b)) (hp' : Δ.Has p' (.id X a b))
    (h₀ : Δ.Has m (.id X (k.subst (inst y)) a))
    (e : Square Δ X k y z q a b p m m') (e' : Square Δ X k y z q a b p' m m') :
    Connected R Δ.ctx (.id X a b) p p' := by
  have c : ∀ {r : Tm S}, Δ.Has r (.id X a b) → Connected R Δ.ctx (.id X a b)
      (Tm.trans X a (k.subst (inst y)) b (Tm.symm X (k.subst (inst y)) a m)
        (Tm.trans X (k.subst (inst y)) a b m r)) r := fun hr =>
    (Connected.assoc₂ h₀.symm₂ h₀ hr).flip.then
      ((Connected.trans₂ (.symm_trans₂ h₀) (.self hr)).then (.refl_trans₂ hr))
  exact (c hp).flip.then ((Connected.trans₂ (.self h₀.symm₂) (e.flip.then e')).then (c hp'))

/-! ## Cancelling a path -/

/-- Cancel a path on the left. -/
theorem Connected.cancel_left {A : Ty S} (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b x))
    (hr : Δ.Has r (.id A b x)) (e : Connected R Δ.ctx (.id A a x) (Tm.trans A a b x p q)
      (Tm.trans A a b x p r)) : Connected R Δ.ctx (.id A b x) q r := by
  have c : ∀ {q : Tm S}, Δ.Has q (.id A b x) → Connected R Δ.ctx (.id A b x)
      (Tm.trans A b a x (Tm.symm A a b p) (Tm.trans A a b x p q)) q := fun hq =>
    (Connected.assoc₂ hp.symm₂ hp hq).flip.then
      ((Connected.trans₂ (.symm_trans₂ hp) (.self hq)).then (.refl_trans₂ hq))
  exact (c hq).flip.then ((Connected.trans₂ (.self hp.symm₂) e).then (c hr))

/-- Cancel a path on the right. -/
theorem Connected.cancel_right {c : Tm S} (hp : Δ.Has p (.id A a b)) (hp' : Δ.Has p' (.id A a b))
    (hq : Δ.Has q (.id A b c))
    (e : Connected R Δ.ctx (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p' q)) :
    Connected R Δ.ctx (.id A a b) p p' := by
  have h : ∀ {p}, Δ.Has p (.id A a b) → Connected R Δ.ctx (.id A a b)
      (Tm.trans A a c b (Tm.trans A a b c p q) (Tm.symm A b c q)) p := fun hp =>
    (Connected.assoc₂ hp hq hq.symm₂).then
      ((Connected.trans₂ (.self hp) (.trans_symm₂ hq)).then (.trans_refl₂ hp))
  exact (h hp).flip.then ((Connected.trans₂ e (.self hq.symm₂)).then (h hp'))

end ComputationalPaths.DependentPath
