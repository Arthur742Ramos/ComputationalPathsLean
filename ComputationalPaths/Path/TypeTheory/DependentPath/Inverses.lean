/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.Universe
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift

/-!
# Functions with inverses

A function `f` with a function `g` and paths from `g (f x)` to `x` and from `f (g y)` to `y` has
an inverse.  This file shows that the inverse is unique up to a path, in any context, for
calculi with the value rule for extensionality.  If types with a code are sets, it holds for
these types without the value rule.  `Univalence.lean` uses this.

* `World.Inverse`: an inverse with coherent paths: the path from `f (g (f x))` to `f x` that
  the second family gives is connected to the image under `f` of the one that the first gives.
* `World.Inverse.right_unique`: the second family is determined by the first.
* `World.Inverse.along_inv`, `World.Inverse.along_fn`: a coherent inverse stays one when `g` or
  `f` changes along a path.
* `World.Inverse.exists_path`: **two coherent inverses of one function** are related by a path
  that carries the families of the one to the families of the other.
* `World.exists_self_inverse`: a function with paths from `f x` to `x` is its own coherent
  inverse.

The path between two inverses `g` and `g₁` comes from extensionality.  Its value at `y` goes from
`g y` to `g (f (g₁ y))` and on to `g₁ y`.  To compare the two families one has to know this value,
and this is where the value rule `Derivable.fnExtBeta` is used.  If `A` is a set, any two
families of paths in it are connected, and the value does not matter.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B X T : Ty S}
variable {a b f f' f₁ g g₁ h h' k k' p q q' r s t u v x y : Tm S}

/-! ## Functions between two types -/

theorem inst_zero (x : Tm S) : inst x 0 = x := rfl

theorem inst₂_one (x p : Tm S) : inst₂ x p 1 = x := rfl

theorem inst₂_zero (x p : Tm S) : inst₂ x p 0 = p := rfl

/-- Functions from `A` to `B`. -/
def Ty.arr (A B : Ty S) : Ty S := .pi A B.wk

/-- Paths from `g (f x)` to `x`, for each `x : A`. -/
def Ty.ret (A : Ty S) (f g : Tm S) : Ty S :=
  .pi A (.id A.wk (.app g.wk (.app f.wk (.var 0))) (.var 0))

@[simp] theorem Ty.arr_subst (A B : Ty S) (σ : Nat → Tm S) :
    Exp.subst (Ty.arr A B) σ = Ty.arr (A.subst σ) (B.subst σ) := by
  simp only [Ty.arr, Exp.subst, wk_subst_lift]

@[simp] theorem Ty.ret_subst (A : Ty S) (f g : Tm S) (σ : Nat → Tm S) :
    Exp.subst (Ty.ret A f g) σ = Ty.ret (A.subst σ) (f.subst σ) (g.subst σ) := by
  simp only [Ty.ret, Exp.subst, wk_subst_lift]; rfl

/-- The path from `f u` to `f v` that a path from `u` to `v` gives. -/
def Tm.cong (B : Ty S) (f u v q : Tm S) : Tm S := Tm.map B (.app f.wk.wk (.var 1)) u v q

/-- The value at `x` of a path from `f` to `f'`. -/
def Tm.happly (B : Ty S) (f f' p x : Tm S) : Tm S := Tm.map B (.app (.var 1) x.wk.wk) f f' p

@[simp] theorem Tm.cong_subst (B : Ty S) (f u v q : Tm S) (σ : Nat → Tm S) :
    (Tm.cong B f u v q).subst σ =
      Tm.cong (B.subst σ) (f.subst σ) (u.subst σ) (v.subst σ) (q.subst σ) := by
  simp only [Tm.cong, Tm.map_subst, Exp.subst, wk_subst_lift]; rfl

@[simp] theorem Tm.happly_subst (B : Ty S) (f f' p x : Tm S) (σ : Nat → Tm S) :
    (Tm.happly B f f' p x).subst σ =
      Tm.happly (B.subst σ) (f.subst σ) (f'.subst σ) (p.subst σ) (x.subst σ) := by
  simp only [Tm.happly, Tm.map_subst, Exp.subst, wk_subst_lift]; rfl

theorem Ty.arr_wk (A B : Ty S) : (Ty.arr A B).wk = Ty.arr A.wk B.wk := by
  simp only [Exp.wk, Exp.ren_eq_subst, Ty.arr_subst]

theorem Ty.ret_wk (A : Ty S) (f g : Tm S) : (Ty.ret A f g).wk = Ty.ret A.wk f.wk g.wk := by
  simp only [Exp.wk, Exp.ren_eq_subst, Ty.ret_subst]

theorem Ty.arr_wk₂ (A B : Ty S) : (Ty.arr A B).wk.wk = Ty.arr A.wk.wk B.wk.wk := by
  rw [← subst_shift₂, Ty.arr_subst, subst_shift₂, subst_shift₂]

theorem Ty.ret_wk₂ (A : Ty S) (f g : Tm S) :
    (Ty.ret A f g).wk.wk = Ty.ret A.wk.wk f.wk.wk g.wk.wk := by
  rw [← subst_shift₂, Ty.ret_subst, subst_shift₂, subst_shift₂, subst_shift₂]

namespace World.Has

theorem arr_app (hf : Δ.Has f (Ty.arr A B)) (hx : Δ.Has x A) : Δ.Has (.app f x) B := by
  have := Has.ap hf hx
  rwa [Exp.wk_inst] at this

theorem ret_app (hh : Δ.Has h (Ty.ret A f g)) (hx : Δ.Has x A) :
    Δ.Has (.app h x) (.id A (.app g (.app f x)) x) := by
  have := Has.ap hh hx
  simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this

/-- Weaken to a world with one more end and path. -/
theorem wk₂ (ht : Δ.Has t T) (hu : Δ.Has u X) : (Δ.path hu).Has t.wk.wk T.wk.wk :=
  .wk₂_tm Δ.ok hu.regular.2 hu ht

theorem cong (hf : Δ.Has f (Ty.arr A B)) (hq : Δ.Has q (.id A u v)) :
    Δ.Has (Tm.cong B f u v q) (.id B (.app f u) (.app f v)) := by
  obtain ⟨hA, hu, hv⟩ := hq.regular.2.id_inv
  have hB := (Has.arr_app hf hu).regular.2
  have hf' := hf.wk₂ hu
  rw [Ty.arr_wk₂] at hf'
  have := Derivable.map Δ.ok hA hB hu hv hq (hf'.arr_app (Hom.end_ok hu))
  simpa only [Tm.cong, Tm.happly, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

theorem happly (hp : Δ.Has p (.id (Ty.arr A B) f f')) (hx : Δ.Has x A) :
    Δ.Has (Tm.happly B f f' p x) (.id B (.app f x) (.app f' x)) := by
  obtain ⟨hP, hf, hf'⟩ := hp.regular.2.id_inv
  have hv := Hom.end_ok hf
  rw [Ty.arr_wk₂] at hv
  have := Derivable.map Δ.ok hP (Has.arr_app hf hx).regular.2 hf hf' hp (hv.arr_app (hx.wk₂ hf))
  simpa only [Tm.cong, Tm.happly, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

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

/-- Connected functions have connected values. -/
theorem fn_app (e : Connected R Δ.ctx (.pi A X) f f') (hx : Δ.Has x A) :
    Connected R Δ.ctx (X.subst (inst x)) (.app f x) (.app f' x) := by
  obtain ⟨hF, hA, hX⟩ := e.has.1.regular.2.pi_inv
  exact .app_congr hF Δ.ok hA hX e.has.1 e.has.2 hx e

theorem ret_app (e : Connected R Δ.ctx (Ty.ret A f g) h h') (hx : Δ.Has x A) :
    Connected R Δ.ctx (.id A (.app g (.app f x)) x) (.app h x) (.app h' x) := by
  have := e.fn_app hx
  simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this

theorem cong_congr (hf : Δ.Has f (Ty.arr A B)) (e : Connected R Δ.ctx (.id A u v) q q') :
    Connected R Δ.ctx (.id B (.app f u) (.app f v)) (Tm.cong B f u v q) (Tm.cong B f u v q') := by
  obtain ⟨r, hr⟩ := e
  have hr : Δ.Has r _ := hr
  have hq := hr.regular.2.id_inv.2.1
  have hv := Hom.end_ok hq
  have hf' := hf.wk₂ hq
  rw [Ty.arr_wk₂] at hf'
  have := along (s := Tm.cong B.wk.wk f.wk.wk u.wk.wk v.wk.wk q.wk.wk)
    (t := Tm.cong B.wk.wk f.wk.wk u.wk.wk v.wk.wk (.var 1)) hr hq (Has.cong hf' (Has.wk₂ hq hq))
    (Has.cong hf' hv) (by
      simp only [Tm.cong_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
      exact self (hf.cong hq))
  simpa only [Tm.cong_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

theorem cong_refl (hf : Δ.Has f (Ty.arr A B)) (hu : Δ.Has u A) :
    Connected R Δ.ctx (.id B (.app f u) (.app f u)) (Tm.cong B f u u (.refl u))
      (.refl (.app f u)) := by
  have hf' := hf.wk₂ hu
  rw [Ty.arr_wk₂] at hf'
  have := Connected.map_refl Δ.ok hu.regular.2 (Has.arr_app hf hu).regular.2 hu
    (hf'.arr_app (Hom.end_ok hu))
  simpa only [Tm.cong, Tm.happly, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

theorem happly_refl (hf : Δ.Has f (Ty.arr A B)) (hx : Δ.Has x A) :
    Connected R Δ.ctx (.id B (.app f x) (.app f x)) (Tm.happly B f f (.refl f) x)
      (.refl (.app f x)) := by
  have hv := Hom.end_ok hf
  rw [Ty.arr_wk₂] at hv
  have := Connected.map_refl Δ.ok hf.regular.2 (Has.arr_app hf hx).regular.2 hf
    (hv.arr_app (hx.wk₂ hf))
  simpa only [Tm.cong, Tm.happly, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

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

end Connected

namespace World.Has

theorem symm₂ (hp : Δ.Has p (.id A a b)) : Δ.Has (Tm.symm A a b p) (.id A b a) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .symm Δ.ok hA ha hb hp

theorem trans₂ (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b x)) :
    Δ.Has (Tm.trans A a b x p q) (.id A a x) :=
  let ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  .trans Δ.ok hA ha hb hq.regular.2.id_inv.2.2 hp hq

end World.Has

/-! ## The path that compares two left inverses -/

/-- The path from `g y` to `g₁ y` for two inverses `g` and `g₁` of `f`, where `q` is a path from
`f z` to `y` and `h` is a path from `g (f z)` to `z`, for `z = g₁ y`. -/
def Tm.compare (A : Ty S) (f g z y q h : Tm S) : Tm S :=
  Tm.trans A (.app g y) (.app g (.app f z)) z
    (Tm.symm A (.app g (.app f z)) (.app g y) (Tm.cong A g (.app f z) y q)) h

@[simp] theorem Tm.compare_subst (A : Ty S) (f g z y q h : Tm S) (σ : Nat → Tm S) :
    (Tm.compare A f g z y q h).subst σ = Tm.compare (A.subst σ) (f.subst σ)
      (g.subst σ) (z.subst σ) (y.subst σ) (q.subst σ) (h.subst σ) := by
  simp only [Tm.compare, Tm.trans_subst, Tm.symm_subst, Tm.cong_subst, Exp.subst]

theorem World.Has.compare (hg : Δ.Has g (Ty.arr B A)) (hq : Δ.Has q (.id B (.app f x) y))
    (hh : Δ.Has h (.id A (.app g (.app f x)) x)) :
    Δ.Has (Tm.compare A f g x y q h) (.id A (.app g y) x) :=
  (Has.symm₂ (Has.cong hg hq)).trans₂ hh

/-- **The comparison of two left inverses undoes itself.**  If the path `q` in `compare` is the
image of a path `p` from `z` to `x`, then the comparison followed by `h` is `p`. -/
theorem Connected.compare (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A))
    (hh : Δ.Has h (Ty.ret A f g)) (hp : Δ.Has p (.id A y x)) :
    Connected R Δ.ctx (.id A y x)
      (Tm.trans A y (.app g (.app f x)) x
        (Tm.symm A (.app g (.app f x)) y
          (Tm.compare A f g y (.app f x) (Tm.cong B f y x p) (.app h y))) (.app h x)) p := by
  have hy := hp.regular.2.id_inv.2.1
  have hv := Hom.end_ok hy
  have hf' := Has.wk₂ hf hy
  have hg' := Has.wk₂ hg hy
  have hh' := Has.wk₂ hh hy
  rw [Ty.arr_wk₂] at hf' hg'
  rw [Ty.ret_wk₂] at hh'
  have := along (s := Tm.trans A.wk.wk y.wk.wk (.app g.wk.wk (.app f.wk.wk (.var 1))) (.var 1)
      (Tm.symm A.wk.wk (.app g.wk.wk (.app f.wk.wk (.var 1))) y.wk.wk
        (Tm.compare A.wk.wk f.wk.wk g.wk.wk y.wk.wk (.app f.wk.wk (.var 1))
          (Tm.cong B.wk.wk f.wk.wk y.wk.wk (.var 1) (.var 0)) (.app h.wk.wk y.wk.wk)))
      (.app h.wk.wk (.var 1))) (t := .var 0) hp hy
    ((Has.symm₂ (Has.compare hg' (Has.cong hf' (Hom.path_ok hy))
      (Has.ret_app hh' (Has.wk₂ hy hy)))).trans₂ (Has.ret_app hh' hv)) (Hom.path_ok hy) (by
    simp only [Tm.trans_subst, Tm.symm_subst, Tm.compare_subst, Tm.cong_subst, Exp.subst,
      Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
    have hfy := Has.arr_app hf hy
    have hhy := Has.ret_app hh hy
    have e₁ : Connected R Δ.ctx (.id A (.app g (.app f y)) y)
        (Tm.compare A f g y (.app f y) (Tm.cong B f y y (.refl y)) (.app h y)) (.app h y) :=
      (Connected.trans₂ ((Connected.symm₂ ((Connected.cong_congr hg (.cong_refl hf hy)).then
        (.cong_refl hg hfy))).then (.symm_refl₂ (Has.arr_app hg hfy))) (.self hhy)).then
        (.refl_trans₂ hhy)
    exact (Connected.trans₂ (Connected.symm₂ e₁) (.self hhy)).then (.symm_trans₂ hhy))
  simpa only [Tm.trans_subst, Tm.symm_subst, Tm.compare_subst, Tm.cong_subst, Exp.subst,
      Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

/-! ## Coherent inverses -/

/-- The type of the paths that make `f`, `g`, `h`, `k` coherent: for each `x : A` a path from
`k (f x)` to the image of `h x` under `f`. -/
def Ty.coh (A B : Ty S) (f g h k : Tm S) : Ty S :=
  .pi A (.id (.id B.wk (.app f.wk (.app g.wk (.app f.wk (.var 0)))) (.app f.wk (.var 0)))
    (.app k.wk (.app f.wk (.var 0)))
    (Tm.cong B.wk f.wk (.app g.wk (.app f.wk (.var 0))) (.var 0) (.app h.wk (.var 0))))

@[simp] theorem Ty.coh_subst (A B : Ty S) (f g h k : Tm S) (σ : Nat → Tm S) :
    Exp.subst (Ty.coh A B f g h k) σ = Ty.coh (A.subst σ) (B.subst σ) (f.subst σ) (g.subst σ)
      (h.subst σ) (k.subst σ) := by
  simp only [Ty.coh, Exp.subst, wk_subst_lift, Tm.cong_subst]; rfl

/-- `g` is an inverse of `f`, by the paths `h` and `k`, and these paths are coherent. -/
structure World.Inverse (Δ : World S R) (A B : Ty S) (f g h k : Tm S) : Prop where
  /-- The function. -/
  fn : Δ.Has f (Ty.arr A B)
  /-- Its inverse. -/
  inv : Δ.Has g (Ty.arr B A)
  /-- The paths from `g (f x)` to `x`. -/
  left : Δ.Has h (Ty.ret A f g)
  /-- The paths from `f (g y)` to `y`. -/
  right : Δ.Has k (Ty.ret B g f)
  /-- The paths fit together. -/
  coh : ∃ c, Δ.Has c (Ty.coh A B f g h k)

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

theorem Inverse.sub (H : Δ.Inverse A B f g h k) (θ : Hom Δ' Δ) :
    Δ'.Inverse (A.subst θ.sub) (B.subst θ.sub) (f.subst θ.sub) (g.subst θ.sub) (h.subst θ.sub)
      (k.subst θ.sub) where
  fn := H.fn.sub' θ (Ty.arr_subst _ _ _)
  inv := H.inv.sub' θ (Ty.arr_subst _ _ _)
  left := H.left.sub' θ (Ty.ret_subst _ _ _ _)
  right := H.right.sub' θ (Ty.ret_subst _ _ _ _)
  coh := let ⟨_, hc⟩ := H.coh; ⟨_, hc.sub' θ (Ty.coh_subst _ _ _ _ _ _ _)⟩

theorem Inverse.more (H : Δ.Inverse A B f g h k) (hT : Derivable R (ty Δ.ctx T)) :
    (Δ.more hT).Inverse A.wk B.wk f.wk g.wk h.wk k.wk := by
  simpa only [subst_drop] using H.sub (Hom.drop hT)

/-- Coherence at a point. -/
theorem Inverse.app (H : Δ.Inverse A B f g h k) (hx : Δ.Has x A) :
    Connected R Δ.ctx (.id B (.app f (.app g (.app f x))) (.app f x)) (.app k (.app f x))
      (Tm.cong B f (.app g (.app f x)) x (.app h x)) := by
  obtain ⟨c, hc⟩ := H.coh
  have := Has.ap hc hx
  simp only [Exp.subst, Exp.wk_inst, inst_zero, Tm.cong_subst] at this
  exact ⟨_, this⟩

/-- Coherence at a variable is enough. -/
theorem Inverse.of (hF : S.Functions) (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A))
    (hh : Δ.Has h (Ty.ret A f g)) (hk : Δ.Has k (Ty.ret B g f)) (hA : Derivable R (ty Δ.ctx A))
    (e : Connected R (Δ.more hA).ctx
      (.id B.wk (.app f.wk (.app g.wk (.app f.wk (.var 0)))) (.app f.wk (.var 0)))
      (.app k.wk (.app f.wk (.var 0)))
      (Tm.cong B.wk f.wk (.app g.wk (.app f.wk (.var 0))) (.var 0) (.app h.wk (.var 0)))) :
    Δ.Inverse A B f g h k :=
  ⟨hf, hg, hh, hk, let ⟨_, hc⟩ := e; ⟨_, .lam hF hA hc.regular.2 hc⟩⟩

theorem Inverse.dom (H : Δ.Inverse A B f g h k) : Derivable R (ty Δ.ctx A) :=
  H.left.regular.2.pi_inv.2.1

theorem Inverse.cod (H : Δ.Inverse A B f g h k) : Derivable R (ty Δ.ctx B) :=
  H.right.regular.2.pi_inv.2.1

theorem Inverse.functions (H : Δ.Inverse A B f g h k) : S.Functions :=
  H.left.regular.2.pi_inv.1

/-- Functions with connected values at a variable are connected. -/
theorem fn_ext (hf : Δ.Has f (.pi A X)) (hf' : Δ.Has f' (.pi A X)) (hA : Derivable R (ty Δ.ctx A))
    (e : Connected R (Δ.more hA).ctx X (.app f.wk (.var 0)) (.app f'.wk (.var 0))) :
    Connected R Δ.ctx (.pi A X) f f' :=
  have H := hf.regular.2.pi_inv
  .fnExt H.1 Δ.ok H.2.1 H.2.2 hf hf' e

theorem _root_.ComputationalPaths.DependentPath.Connected.ret_more
    (e : Connected R Δ.ctx (Ty.ret A f g) h h') (hT : Derivable R (ty Δ.ctx T)) :
    Connected R (Δ.more hT).ctx (Ty.ret A.wk f.wk g.wk) h.wk h'.wk := by
  have := e.sub (Hom.drop hT)
  rw [Ty.ret_subst] at this
  simpa only [subst_drop] using this

/-- Connected families of paths may replace the given ones. -/
theorem Inverse.congr (H : Δ.Inverse A B f g h k) (e : Connected R Δ.ctx (Ty.ret A f g) h h')
    (e' : Connected R Δ.ctx (Ty.ret B g f) k k') : Δ.Inverse A B f g h' k' := by
  refine .of H.functions H.fn H.inv e.has.2 e'.has.2 H.dom ?_
  have M := H.more H.dom
  have hx := more_var H.dom
  have E := e.ret_more H.dom
  have E' := e'.ret_more H.dom
  exact ((E'.ret_app (Has.arr_app M.fn hx)).flip.then (M.app hx)).then
    (.cong_congr M.fn (E.ret_app hx))

/-- **The second family is determined by the first.** -/
theorem Inverse.right_unique (H : Δ.Inverse A B f g h k) (H' : Δ.Inverse A B f g h' k')
    (e : Connected R Δ.ctx (Ty.ret A f g) h h') : Connected R Δ.ctx (Ty.ret B g f) k k' := by
  have point : ∀ {Δ : World S R} {A B : Ty S} {f g h h' k k' y : Tm S},
      Δ.Inverse A B f g h k → Δ.Inverse A B f g h' k' → Connected R Δ.ctx (Ty.ret A f g) h h' →
      Δ.Has y B → Connected R Δ.ctx (.id B (.app f (.app g y)) y) (.app k y) (.app k' y) := by
    intro Δ A B f g h h' k k' y H H' e hy
    have hgy := Has.arr_app H.inv hy
    have hb := Has.arr_app H.fn hgy
    have hK := Has.wk₂ H.right hb
    have hK' := Has.wk₂ H'.right hb
    rw [Ty.ret_wk₂] at hK hK'
    have hv := Hom.end_ok hb
    have := Connected.along (s := .app k.wk.wk (.var 1)) (t := .app k'.wk.wk (.var 1))
      (Has.ret_app H.right hy) hb (Has.ret_app hK hv) (Has.ret_app hK' hv) (by
        simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
        exact ((H.app hgy).then (.cong_congr H.fn (e.ret_app hgy))).then (H'.app hgy).flip)
    simpa only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using this
  refine fn_ext H.right H'.right H.cod ?_
  exact point (H.more H.cod) (H'.more H.cod) (e.ret_more H.cod) (more_var H.cod)

/-! ## Changing the inverse along a path -/

end World

/-- The paths from `g₁ (f x)` to `x` that come from `h`, along a path `r` from `g` to `g₁`. -/
def Tm.leftAlong (A : Ty S) (f g g₁ r h : Tm S) : Tm S :=
  .J (Ty.ret A.wk.wk f.wk.wk (.var 1)) g h g₁ r

/-- The paths from `f (g₁ y)` to `y` that come from `k`, along a path `r` from `g` to `g₁`. -/
def Tm.rightAlong (B : Ty S) (f g g₁ r k : Tm S) : Tm S :=
  .J (Ty.ret B.wk.wk (.var 1) f.wk.wk) g k g₁ r

@[simp] theorem Tm.leftAlong_subst (A : Ty S) (f g g₁ r h : Tm S) (σ : Nat → Tm S) :
    (Tm.leftAlong A f g g₁ r h).subst σ = Tm.leftAlong (A.subst σ) (f.subst σ) (g.subst σ)
      (g₁.subst σ) (r.subst σ) (h.subst σ) := by
  rw [Tm.leftAlong, Exp.subst, Ty.ret_subst, wk_subst_lift, wk_subst_lift, wk_subst_lift,
    wk_subst_lift]; rfl

@[simp] theorem Tm.rightAlong_subst (B : Ty S) (f g g₁ r k : Tm S) (σ : Nat → Tm S) :
    (Tm.rightAlong B f g g₁ r k).subst σ = Tm.rightAlong (B.subst σ) (f.subst σ) (g.subst σ)
      (g₁.subst σ) (r.subst σ) (k.subst σ) := by
  rw [Tm.rightAlong, Exp.subst, Ty.ret_subst, wk_subst_lift, wk_subst_lift, wk_subst_lift,
    wk_subst_lift]; rfl

namespace World

theorem ret_ty (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A)) :
    Derivable R (ty Δ.ctx (Ty.ret A f g)) := by
  obtain ⟨hF, hA, _⟩ := hf.regular.2.pi_inv
  have hx := more_var hA
  have hf' := Has.more hf hA
  have hg' := Has.more hg hA
  rw [Ty.arr_wk] at hf' hg'
  exact .pi hF hA (.id hx.regular.2 (Has.arr_app hg' (Has.arr_app hf' hx)) hx)

theorem coh_ty (hf : Δ.Has f (Ty.arr A B))
    (hh : Δ.Has h (Ty.ret A f g)) (hk : Δ.Has k (Ty.ret B g f)) :
    Derivable R (ty Δ.ctx (Ty.coh A B f g h k)) := by
  obtain ⟨hF, hA, _⟩ := hf.regular.2.pi_inv
  have hx := more_var hA
  have hf' := Has.more hf hA
  have hh' := Has.more hh hA
  have hk' := Has.more hk hA
  rw [Ty.arr_wk] at hf'
  rw [Ty.ret_wk] at hh' hk'
  have := Has.ret_app hk' (Has.arr_app hf' hx)
  exact .pi hF hA (.id this.regular.2 this (Has.cong hf' (Has.ret_app hh' hx)))

theorem leftAlong_ty (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A)) :
    Derivable R (ty (Δ.path hg).ctx (Ty.ret A.wk.wk f.wk.wk (.var 1))) := by
  have hf' := Has.wk₂ hf hg
  have hv := Hom.end_ok hg
  rw [Ty.arr_wk₂] at hf' hv
  exact ret_ty hf' hv

theorem rightAlong_ty (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A)) :
    Derivable R (ty (Δ.path hg).ctx (Ty.ret B.wk.wk (.var 1) f.wk.wk)) := by
  have hf' := Has.wk₂ hf hg
  have hv := Hom.end_ok hg
  rw [Ty.arr_wk₂] at hf' hv
  exact ret_ty hv hf'

theorem Has.leftAlong (hf : Δ.Has f (Ty.arr A B)) (hr : Δ.Has r (.id (Ty.arr B A) g g₁))
    (hh : Δ.Has h (Ty.ret A f g)) :
    Δ.Has (Tm.leftAlong A f g g₁ r h) (Ty.ret A f g₁) := by
  obtain ⟨hP, hg, hg₁⟩ := hr.regular.2.id_inv
  have := Derivable.J hP hg hg₁ hr (leftAlong_ty hf hg) (d := h) (by
    simpa only [Ty.ret_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] using hh)
  rw [Ty.ret_subst] at this
  simpa only [Tm.leftAlong, Tm.rightAlong, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] using this

theorem Has.rightAlong (hf : Δ.Has f (Ty.arr A B)) (hr : Δ.Has r (.id (Ty.arr B A) g g₁))
    (hk : Δ.Has k (Ty.ret B g f)) :
    Δ.Has (Tm.rightAlong B f g g₁ r k) (Ty.ret B g₁ f) := by
  obtain ⟨hP, hg, hg₁⟩ := hr.regular.2.id_inv
  have := Derivable.J hP hg hg₁ hr (rightAlong_ty hf hg) (d := k) (by
    simpa only [Ty.ret_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] using hk)
  rw [Ty.ret_subst] at this
  simpa only [Tm.leftAlong, Tm.rightAlong, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] using this

theorem leftAlong_refl (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A))
    (hh : Δ.Has h (Ty.ret A f g)) :
    Connected R Δ.ctx (Ty.ret A f g) (Tm.leftAlong A f g g (.refl g) h) h := by
  have := Derivable.jBeta hg.regular.2 hg (leftAlong_ty hf hg) (d := h) (by
    simpa only [Ty.ret_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] using hh)
  rw [Ty.ret_subst] at this
  simp only [Exp.wk_wk_inst₂, Exp.subst, inst₂_one] at this
  exact ⟨_, this⟩

theorem rightAlong_refl (hf : Δ.Has f (Ty.arr A B)) (hg : Δ.Has g (Ty.arr B A))
    (hk : Δ.Has k (Ty.ret B g f)) :
    Connected R Δ.ctx (Ty.ret B g f) (Tm.rightAlong B f g g (.refl g) k) k := by
  have := Derivable.jBeta hg.regular.2 hg (rightAlong_ty hf hg) (d := k) (by
    simpa only [Ty.ret_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] using hk)
  rw [Ty.ret_subst] at this
  simp only [Exp.wk_wk_inst₂, Exp.subst, inst₂_one] at this
  exact ⟨_, this⟩

/-- A type with a term at the start of a path has one at its end. -/
theorem exists_along (hp : Δ.Has p (.id A a b)) (ha : Δ.Has a A)
    (hT : Derivable R (ty (Δ.path ha).ctx T)) (h : ∃ t, Δ.Has t (T.subst (inst₂ a (.refl a)))) :
    ∃ t, Δ.Has t (T.subst (inst₂ b p)) :=
  let ⟨_, ht⟩ := h
  ⟨_, .J ha.regular.2 ha hp.regular.2.id_inv.2.2 hp hT ht⟩

/-- A term at the start of a path extends along the path, up to connection. -/
theorem exists_over (ha : Δ.Has a A) (hT : Derivable R (ty (Δ.path ha).ctx T))
    (ht : Δ.Has t (T.subst (inst₂ a (.refl a)))) : ∃ s, (Δ.path ha).Has s T ∧
      Connected R Δ.ctx (T.subst (inst₂ a (.refl a))) (s.subst (inst₂ a (.refl a))) t :=
  ⟨_, jOver_spec ha hT ht⟩

/-- An inverse that is changed along a path is an inverse. -/
theorem Inverse.along_inv (H : Δ.Inverse A B f g h k) (hr : Δ.Has r (.id (Ty.arr B A) g g₁)) :
    Δ.Inverse A B f g₁ (Tm.leftAlong A f g g₁ r h) (Tm.rightAlong B f g g₁ r k) := by
  refine ⟨H.fn, hr.regular.2.id_inv.2.2, Has.leftAlong H.fn hr H.left,
    Has.rightAlong H.fn hr H.right, ?_⟩
  have hf := Has.wk₂ H.fn H.inv
  have hg := Has.wk₂ H.inv H.inv
  have hh := Has.wk₂ H.left H.inv
  have hk := Has.wk₂ H.right H.inv
  have hv := Hom.end_ok H.inv
  have hq := Hom.path_ok H.inv
  rw [Ty.arr_wk₂] at hf hg hv hq
  rw [Ty.ret_wk₂] at hh hk
  have := exists_along hr H.inv
    (coh_ty hf (Has.leftAlong hf hq hh) (Has.rightAlong hf hq hk)) (by
      simp only [Ty.coh_subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, Exp.subst,
        inst₂_one, inst₂_zero]
      exact (H.congr (leftAlong_refl H.fn H.inv H.left).flip
        (rightAlong_refl H.fn H.inv H.right).flip).coh)
  simpa only [Ty.coh_subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, Exp.subst,
    inst₂_one, inst₂_zero] using this

/-- A function that is changed along a path keeps its inverse. -/
theorem Inverse.along_fn (H : Δ.Inverse A B f g h k) (hr : Δ.Has r (.id (Ty.arr A B) f f₁)) :
    Δ.Inverse A B f₁ g (Tm.rightAlong A g f f₁ r h) (Tm.leftAlong B g f f₁ r k) := by
  refine ⟨hr.regular.2.id_inv.2.2, H.inv, Has.rightAlong H.inv hr H.left,
    Has.leftAlong H.inv hr H.right, ?_⟩
  have hf := Has.wk₂ H.fn H.fn
  have hg := Has.wk₂ H.inv H.fn
  have hh := Has.wk₂ H.left H.fn
  have hk := Has.wk₂ H.right H.fn
  have hv := Hom.end_ok H.fn
  have hq := Hom.path_ok H.fn
  rw [Ty.arr_wk₂] at hf hg hv hq
  rw [Ty.ret_wk₂] at hh hk
  have := exists_along hr H.fn
    (coh_ty hv (Has.rightAlong hg hq hh) (Has.leftAlong hg hq hk)) (by
      simp only [Ty.coh_subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, Exp.subst,
        inst₂_one, inst₂_zero]
      exact (H.congr (rightAlong_refl H.inv H.fn H.left).flip
        (leftAlong_refl H.inv H.fn H.right).flip).coh)
  simpa only [Ty.coh_subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, Exp.subst,
    inst₂_one, inst₂_zero] using this

/-- The beta step of an abstraction. -/
theorem lam_app (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A)) (ht : (Δ.more hA).Has t X)
    (hx : Δ.Has x A) : Connected R Δ.ctx (X.subst (inst x)) (.app (.lam A X t) x)
      (t.subst (inst x)) :=
  ⟨_, .lamBeta hF hA ht.regular.2 ht hx⟩

/-! ## Two inverses of one function -/

end World

/-- The type of the families of paths from `g y` to `g' y`. -/
def Ty.htpy (A B : Ty S) (g g' : Tm S) : Ty S :=
  .pi A (.id B.wk (.app g.wk (.var 0)) (.app g'.wk (.var 0)))

/-- The paths from `g y` to `g₁ y` for two inverses `g` and `g₁` of `f`. -/
def Tm.compareFn (A B : Ty S) (f g g₁ h k₁ : Tm S) : Tm S :=
  .lam B (.id A.wk (.app g.wk (.var 0)) (.app g₁.wk (.var 0)))
    (Tm.compare A.wk f.wk g.wk (.app g₁.wk (.var 0)) (.var 0) (.app k₁.wk (.var 0))
      (.app h.wk (.app g₁.wk (.var 0))))

/-- The path between two inverses of one function. -/
def Tm.inversePath (A B : Ty S) (f g g₁ h k₁ : Tm S) : Tm S :=
  .fnExt B A.wk g g₁ (Tm.compareFn A B f g g₁ h k₁)

@[simp] theorem Tm.compareFn_subst (A B : Ty S) (f g g₁ h k₁ : Tm S) (σ : Nat → Tm S) :
    (Tm.compareFn A B f g g₁ h k₁).subst σ = Tm.compareFn (A.subst σ) (B.subst σ) (f.subst σ)
      (g.subst σ) (g₁.subst σ) (h.subst σ) (k₁.subst σ) := by
  simp only [Tm.compareFn, Tm.compare_subst, Exp.subst, wk_subst_lift]; rfl

@[simp] theorem Tm.inversePath_subst (A B : Ty S) (f g g₁ h k₁ : Tm S) (σ : Nat → Tm S) :
    (Tm.inversePath A B f g g₁ h k₁).subst σ = Tm.inversePath (A.subst σ) (B.subst σ) (f.subst σ)
      (g.subst σ) (g₁.subst σ) (h.subst σ) (k₁.subst σ) := by
  simp only [Tm.inversePath, Tm.compareFn_subst, Exp.subst, wk_subst_lift]

theorem Tm.valueAt_wk (B : Ty S) (f f' p x : Tm S) :
    Tm.valueAt B.wk f f' p x = Tm.happly B f f' p x := by
  simp only [Tm.valueAt, Tm.happly, Exp.wk_inst]

namespace World

theorem Inverse.compareFn (H : Δ.Inverse A B f g h k) (H₁ : Δ.Inverse A B f g₁ h₁ k₁) :
    Δ.Has (Tm.compareFn A B f g g₁ h k₁) (Ty.htpy B A g g₁) := by
  have M := H.more H.cod
  have M₁ := H₁.more H.cod
  have hy := more_var H.cod
  have hgy := Has.arr_app M₁.inv hy
  have := Has.compare M.inv (Has.ret_app M₁.right hy) (Has.ret_app M.left hgy)
  exact .lam H.functions H.cod this.regular.2 this

theorem Inverse.inversePath (H : Δ.Inverse A B f g h k) (H₁ : Δ.Inverse A B f g₁ h₁ k₁) :
    Δ.Has (Tm.inversePath A B f g g₁ h k₁) (.id (Ty.arr B A) g g₁) :=
  have P := H.inv.regular.2.pi_inv
  .fnExt P.1 P.2.1 P.2.2 H.inv H₁.inv (H.compareFn H₁)

/-- The value of the path between two inverses.  This uses the value rule for extensionality. -/
theorem Inverse.inversePath_app (hE : S.ExtBeta) (H : Δ.Inverse A B f g h k)
    (H₁ : Δ.Inverse A B f g₁ h₁ k₁) (hy : Δ.Has y B) :
    Connected R Δ.ctx (.id A (.app g y) (.app g₁ y))
      (Tm.happly A g g₁ (Tm.inversePath A B f g g₁ h k₁) y)
      (Tm.compare A f g (.app g₁ y) y (.app k₁ y) (.app h (.app g₁ y))) := by
  have P := H.inv.regular.2.pi_inv
  have e := Connected.fnExtBeta P.1 Δ.ok P.2.1 P.2.2 hE H.inv H₁.inv (H.compareFn H₁) hy
  rw [Tm.valueAt_wk, Exp.wk_inst] at e
  refine Connected.then e ?_
  have M := H.more H.cod
  have M₁ := H₁.more H.cod
  have hv := more_var H.cod
  have := lam_app P.1 H.cod
    (Has.compare M.inv (Has.ret_app M₁.right hv) (Has.ret_app M.left (Has.arr_app M₁.inv hv))) hy
  simpa only [Tm.compareFn, Exp.subst, Tm.compare_subst, Exp.wk_inst, inst_zero] using this

/-- The values of `leftAlong`. -/
theorem leftAlong_app (hf : Δ.Has f (Ty.arr A B)) (hr : Δ.Has r (.id (Ty.arr B A) g g₁))
    (hh : Δ.Has h (Ty.ret A f g)) (hx : Δ.Has x A) :
    Connected R Δ.ctx (.id A (.app g₁ (.app f x)) x) (.app (Tm.leftAlong A f g g₁ r h) x)
      (Tm.trans A (.app g₁ (.app f x)) (.app g (.app f x)) x
        (Tm.symm A (.app g (.app f x)) (.app g₁ (.app f x)) (Tm.happly A g g₁ r (.app f x)))
        (.app h x)) := by
  have hg := hr.regular.2.id_inv.2.1
  have hf' := Has.wk₂ hf hg
  have hh' := Has.wk₂ hh hg
  have hx' := Has.wk₂ hx hg
  have hq := Hom.path_ok hg
  rw [Ty.arr_wk₂] at hf' hq
  rw [Ty.ret_wk₂] at hh'
  have hfx := Has.arr_app hf hx
  have := Connected.along (s := .app (Tm.leftAlong A.wk.wk f.wk.wk g.wk.wk (.var 1) (.var 0)
      h.wk.wk) x.wk.wk)
    (t := Tm.trans A.wk.wk (.app (.var 1) (.app f.wk.wk x.wk.wk))
      (.app g.wk.wk (.app f.wk.wk x.wk.wk)) x.wk.wk
      (Tm.symm A.wk.wk (.app g.wk.wk (.app f.wk.wk x.wk.wk)) (.app (.var 1) (.app f.wk.wk x.wk.wk))
        (Tm.happly A.wk.wk g.wk.wk (.var 1) (.var 0) (.app f.wk.wk x.wk.wk)))
      (.app h.wk.wk x.wk.wk)) hr hg (Has.ret_app (Has.leftAlong hf' hq hh') hx')
    ((Has.symm₂ (Has.happly hq (Has.arr_app hf' hx'))).trans₂ (Has.ret_app hh' hx')) (by
      simp only [Exp.subst, Tm.leftAlong_subst, Tm.trans_subst, Tm.symm_subst, Tm.happly_subst,
        Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      have hhx := Has.ret_app hh hx
      refine ((leftAlong_refl hf hg hh).ret_app hx).then (Connected.flip ?_)
      exact (Connected.trans₂ ((Connected.symm₂ (.happly_refl hg hfx)).then
        (.symm_refl₂ (Has.arr_app hg hfx))) (.self hhx)).then (.refl_trans₂ hhx))
  simpa only [Exp.subst, Tm.leftAlong_subst, Tm.trans_subst, Tm.symm_subst, Tm.happly_subst,
    Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

theorem Inverse.leftAlong_inversePath_app (hE : S.ExtBeta) (H : Δ.Inverse A B f g h k)
    (H₁ : Δ.Inverse A B f g₁ h₁ k₁) (hx : Δ.Has x A) :
    Connected R Δ.ctx (.id A (.app g₁ (.app f x)) x)
      (.app (Tm.leftAlong A f g g₁ (Tm.inversePath A B f g g₁ h k₁) h) x) (.app h₁ x) := by
  have hfx := Has.arr_app H.fn hx
  have hz := Has.arr_app H₁.inv hfx
  have hhx := Has.ret_app H.left hx
  refine (leftAlong_app H.fn (H.inversePath H₁) H.left hx).then (Connected.then ?_
    (.compare H.fn H.inv H.left (Has.ret_app H₁.left hx)))
  refine .trans₂ (.symm₂ ((H.inversePath_app hE H₁ hfx).then ?_)) (.self hhx)
  exact .trans₂ (.symm₂ (.cong_congr H.inv (H₁.app hx))) (.self (Has.ret_app H.left hz))

/-- **Two inverses of one function are the same, up to a path.**  There is a path from one
inverse to the other that carries one family of paths to the other. -/
theorem Inverse.exists_path (hE : S.ExtBeta ∨ S.Sets ∧ A.HasCode) (H : Δ.Inverse A B f g h k)
    (H₁ : Δ.Inverse A B f g₁ h₁ k₁) : ∃ r, Δ.Has r (.id (Ty.arr B A) g g₁) ∧
      Connected R Δ.ctx (Ty.ret A f g₁) (Tm.leftAlong A f g g₁ r h) h₁ ∧
      Connected R Δ.ctx (Ty.ret B g₁ f) (Tm.rightAlong B f g g₁ r k) k₁ := by
  have hr := H.inversePath H₁
  have L := H.along_inv hr
  have e : Connected R Δ.ctx (Ty.ret A f g₁)
      (Tm.leftAlong A f g g₁ (Tm.inversePath A B f g g₁ h k₁) h) h₁ := by
    refine fn_ext L.left H₁.left H.dom ?_
    have hx := more_var H.dom
    rcases hE with hE | ⟨hT, hA⟩
    case inr =>
      have hl := Has.ret_app (L.more H.dom).left hx
      exact ⟨_, .isSet hT (hA.ren _) hl.regular.2.id_inv.1 hl (Has.ret_app (H₁.more H.dom).left hx)⟩
    have := (H.more H.dom).leftAlong_inversePath_app hE (H₁.more H.dom) hx
    have w : (Tm.leftAlong A f g g₁ (Tm.inversePath A B f g g₁ h k₁) h).wk = Tm.leftAlong A.wk f.wk
        g.wk g₁.wk (Tm.inversePath A.wk B.wk f.wk g.wk g₁.wk h.wk k₁.wk) h.wk := by
      rw [← subst_drop _ H.dom, Tm.leftAlong_subst, Tm.inversePath_subst]
      simp only [subst_drop]
    rw [w]; exact this
  exact ⟨_, hr, e, L.right_unique H₁ e⟩

/-! ## The identity function -/

/-- For a family `b` of paths `b x` from `f x` to `x`, the function `f` is its own inverse. -/
theorem exists_self_inverse (hf : Δ.Has f (Ty.arr A A))
    (hb : Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0)))) :
    ∃ h, Δ.Inverse A A f f h h := by
  obtain ⟨hF, hA, _⟩ := hf.regular.2.pi_inv
  let step (A : Ty S) (f b x : Tm S) : Tm S :=
    Tm.trans A (.app f (.app f x)) (.app f x) x (.app b (.app f x)) (.app b x)
  -- the value of `b`
  have val : ∀ {Δ : World S R} {A : Ty S} {f b x : Tm S},
      Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))) → Δ.Has x A →
      Δ.Has (.app b x) (.id A (.app f x) x) := by
    intro Δ A f b x hb hx
    have := Has.ap hb hx
    simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this
  -- the image of a path is the path itself, moved by `b`
  have nat : ∀ {Δ : World S R} {A : Ty S} {f b u v q : Tm S}, Δ.Has f (Ty.arr A A) →
      Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))) → Δ.Has q (.id A u v) →
      Connected R Δ.ctx (.id A (.app f u) (.app f v)) (Tm.cong A f u v q)
        (Tm.trans A (.app f u) u (.app f v) (.app b u)
          (Tm.trans A u v (.app f v) q (Tm.symm A (.app f v) v (.app b v)))) := by
    intro Δ A f b u v q hf hb hq
    have hu := hq.regular.2.id_inv.2.1
    have hf' := Has.wk₂ hf hu
    have hb' := Has.wk₂ hb hu
    have hv := Hom.end_ok hu
    have hp := Hom.path_ok hu
    rw [Ty.arr_wk₂] at hf'
    have e : (Exp.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))).wk.wk =
        .pi A.wk.wk (.id A.wk.wk.wk (.app f.wk.wk.wk (.var 0)) (.var 0)) := by
      rw [← subst_shift₂]; simp only [Exp.subst, wk_subst_lift, subst_shift₂]; rfl
    rw [e] at hb'
    have := Connected.along (s := Tm.cong A.wk.wk f.wk.wk u.wk.wk (.var 1) (.var 0))
      (t := Tm.trans A.wk.wk (.app f.wk.wk u.wk.wk) u.wk.wk (.app f.wk.wk (.var 1))
        (.app b.wk.wk u.wk.wk) (Tm.trans A.wk.wk u.wk.wk (.var 1) (.app f.wk.wk (.var 1)) (.var 0)
          (Tm.symm A.wk.wk (.app f.wk.wk (.var 1)) (.var 1) (.app b.wk.wk (.var 1))))) hq hu
      (Has.cong hf' hp) ((val hb' (Has.wk₂ hu hu)).trans₂ (Has.trans₂ hp (Has.symm₂ (val hb' hv))))
      (by
        simp only [Exp.subst, Tm.trans_subst, Tm.symm_subst, Tm.cong_subst, Exp.wk_wk_inst₂,
          inst₂_one, inst₂_zero]
        have hbu := val hb hu
        obtain ⟨hA, h₁, h₂⟩ := hbu.regular.2.id_inv
        exact (Connected.cong_refl hf hu).then (Connected.flip ((Connected.trans₂ (.self hbu)
          (.refl_trans₂ (Has.symm₂ hbu))).then (.trans_symm Δ.ok hA h₁ h₂ hbu))))
    simpa only [Exp.subst, Tm.trans_subst, Tm.symm_subst, Tm.cong_subst, Exp.wk_wk_inst₂,
          inst₂_one, inst₂_zero] using this
  have hs : ∀ {Δ : World S R} {A : Ty S} {f b x : Tm S}, Δ.Has f (Ty.arr A A) →
      Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))) → Δ.Has x A →
      Δ.Has (step A f b x) (.id A (.app f (.app f x)) x) := fun hf hb hx =>
    (val hb (Has.arr_app hf hx)).trans₂ (val hb hx)
  have more : ∀ {Δ : World S R} {A T : Ty S} {f b : Tm S} (hT : Derivable R (ty Δ.ctx T)),
      Δ.Has f (Ty.arr A A) → Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))) →
      (Δ.more hT).Has f.wk (Ty.arr A.wk A.wk) ∧
      (Δ.more hT).Has b.wk (.pi A.wk (.id A.wk.wk (.app f.wk.wk (.var 0)) (.var 0))) := by
    intro Δ A T f b hT hf hb
    have hf' := hf.sub (Hom.drop hT)
    have hb' := hb.sub (Hom.drop hT)
    rw [Ty.arr_subst] at hf'
    simp only [Exp.subst, wk_subst_lift, subst_drop] at hf' hb'
    exact ⟨hf', hb'⟩
  let H (A : Ty S) (f b : Tm S) : Tm S := .lam A (.id A.wk (.app f.wk (.app f.wk (.var 0)))
    (.var 0)) (step A.wk f.wk b.wk (.var 0))
  have hH : ∀ {Δ : World S R} {A : Ty S} {f b : Tm S}, Δ.Has f (Ty.arr A A) →
      Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))) →
      Δ.Has (H A f b) (Ty.ret A f f) := by
    intro Δ A f b hf hb
    have hA := hf.regular.2.pi_inv.2.1
    have := hs (more hA hf hb).1 (more hA hf hb).2 (more_var hA)
    exact .lam hF hA this.regular.2 this
  have hHx : ∀ {Δ : World S R} {A : Ty S} {f b x : Tm S}, Δ.Has f (Ty.arr A A) →
      Δ.Has b (.pi A (.id A.wk (.app f.wk (.var 0)) (.var 0))) → Δ.Has x A →
      Connected R Δ.ctx (.id A (.app f (.app f x)) x) (.app (H A f b) x) (step A f b x) := by
    intro Δ A f b x hf hb hx
    have hA := hf.regular.2.pi_inv.2.1
    have := lam_app hF hA (hs (more hA hf hb).1 (more hA hf hb).2 (more_var hA)) hx
    simpa only [step, H, Exp.subst, Tm.trans_subst, Exp.wk_inst, inst_zero] using this
  refine ⟨H A f b, .of hF hf hf (hH hf hb) (hH hf hb) hA ?_⟩
  obtain ⟨hf', hb'⟩ := more hA hf hb
  have hx := more_var hA
  have w : (H A f b).wk = H A.wk f.wk b.wk := by
    rw [← subst_drop _ hA]
    simp only [H, step, Tm.trans_subst, Exp.subst, wk_subst_lift, subst_drop]; rfl
  rw [w]
  have hfx := Has.arr_app hf' hx
  have h₁ := val hb' hfx
  have h₂ := val hb' hx
  have h₂' := Has.symm₂ h₂
  obtain ⟨hA', a₁, a₂⟩ := h₁.regular.2.id_inv
  have a₃ := h₂.regular.2.id_inv.2.2
  refine (hHx hf' hb' hfx).then (Connected.flip ((Connected.cong_congr hf' (hHx hf' hb' hx)).then
    ((nat hf' hb' (hs hf' hb' hx)).then (.trans₂ (.self (val hb' a₁)) ?_))))
  have ok := (Δ.more hA).ok
  exact ((Connected.assoc ok hA' a₁ a₂ a₃ a₂ h₁ h₂ h₂').then (.trans₂ (.self h₁)
    (.trans_symm ok hA' a₂ a₃ h₂))).then (.trans_refl ok hA' a₁ a₂ h₁)

end World

end ComputationalPaths.DependentPath
