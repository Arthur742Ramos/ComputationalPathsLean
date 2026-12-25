/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Inverses

/-!
# Functions with contractible fibres

The fibre of `f` at `y` is the type of the pairs of a point `x` and a path from `f x` to `y`.  A
function has an inverse exactly when all its fibres are contractible, and this file proves it
inside the calculus, in any context.  Contractible fibres have an advantage over inverses with
coherent paths: any two terms that say that the fibres of `f` are contractible are connected, and
the proof needs only that functions with connected values are connected.  It does not need the
value rule for extensionality, which `Inverses.lean` uses to compare two inverses.
`Univalence.lean` uses this.

* `World.pair_over`: a path between first components and a second component along it give a path
  between pairs.
* `Ty.contr`: the type of a point with a path from it to every point.
* `World.contr_unique`: two terms of `Ty.contr Z` are connected.
* `Ty.isEquiv`: the type that says that the fibres of a function are contractible.
* `World.isEquiv_unique`: **contractible fibres hold in one way only**, up to a path.
* `World.Inverse.exists_isEquiv`: a function with a coherent inverse has contractible fibres.
* `World.Has.exists_inverse`: a function with contractible fibres has an inverse.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B T X Z : Ty S}
variable {a a' b b' c c' e e' f g h k p q r s t u v w x y z : Tm S}

/-! ## Paths between pairs -/

namespace World

/-- The second components of pairs whose first component moves along a path. -/
theorem pair_over (hB : Derivable R (ty (A :: Δ.ctx) B)) (hp : Δ.Has p (.id A a b))
    (ha : Δ.Has a A) (hc : (Δ.path ha).Has c
      ((B.subst (lift (Hom.back ha).sub)).subst (inst (.var 1)))) :
    Connected R Δ.ctx (.sig A B) (.pair B a (c.subst (inst₂ a (.refl a))))
      (.pair B b (c.subst (inst₂ b p))) := by
  have hA := ha.regular.2
  have hA' := hA.subStable _ _ (Δ.path ha).ok (Hom.back ha).ok
  have hB' : Derivable R (ty (A.subst (Hom.back ha).sub :: (Δ.path ha).ctx)
      (B.subst (lift (Hom.back ha).sub))) :=
    hB.subStable _ _ ((Δ.path ha).ok.cons hA') (Hom.under _ hA hA').ok
  have hv := Hom.end_ok ha
  rw [← Hom.subst_back _ ha] at hv
  have hr := Derivable.refl hA ha
  have hc₀ := hc.sub (Hom.base ha)
  change Δ.Has (Exp.subst _ (inst₂ _ _)) (Exp.subst _ (inst₂ _ _)) at hc₀
  simp only [inst_subst₁, back_inst₂_lift, Exp.subst, inst₂_one] at hc₀
  have h₀ : Δ.Has (.pair B a (c.subst (inst₂ a (.refl a)))) (.sig A B) := .pair hA hB ha hc₀
  have h₀' := h₀.sub (Hom.back ha)
  have := Connected.along (T := (Exp.sig A B).subst (Hom.back ha).sub)
    (s := (Exp.pair B a (c.subst (inst₂ a (.refl a)))).subst (Hom.back ha).sub)
    (t := .pair (B.subst (lift (Hom.back ha).sub)) (.var 1) c) hp ha h₀' (.pair hA' hB' hv hc) (by
      simp only [back_inst₂]
      simp only [Exp.subst, back_inst₂_lift, inst₂_one]
      exact .self h₀)
  simp only [back_inst₂] at this
  simpa only [Exp.subst, back_inst₂_lift, inst₂_one] using this

/-- Connected second components give connected pairs. -/
theorem pair_congr (hB : Derivable R (ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (e : Connected R Δ.ctx (B.subst (inst a)) b b') :
    Connected R Δ.ctx (.sig A B) (.pair B a b) (.pair B a b') := by
  have hA := ha.regular.2
  obtain ⟨r, hr⟩ := e
  have hr : Δ.Has r _ := hr
  obtain ⟨_, hb, _⟩ := hr.regular.2.id_inv
  have hA' := hA.subStable _ _ (Δ.path hb).ok (Hom.back hb).ok
  have hB' : Derivable R (ty (A.subst (Hom.back hb).sub :: (Δ.path hb).ctx)
      (B.subst (lift (Hom.back hb).sub))) :=
    hB.subStable _ _ ((Δ.path hb).ok.cons hA') (Hom.under _ hA hA').ok
  have hv := Hom.end_ok hb
  rw [← Hom.subst_back _ hb, inst_subst₁] at hv
  have h₀ : Δ.Has (.pair B a b) (.sig A B) := .pair hA hB ha hb
  have := Connected.along (T := (Exp.sig A B).subst (Hom.back hb).sub)
    (s := (Exp.pair B a b).subst (Hom.back hb).sub)
    (t := .pair (B.subst (lift (Hom.back hb).sub)) (a.subst (Hom.back hb).sub) (.var 1)) hr hb
    (h₀.sub (Hom.back hb)) (.pair hA' hB' (ha.sub (Hom.back hb)) hv) (by
      simp only [back_inst₂]
      simp only [Exp.subst, back_inst₂, back_inst₂_lift, inst₂_one]
      exact .self h₀)
  simp only [back_inst₂] at this
  simpa only [Exp.subst, back_inst₂, back_inst₂_lift, inst₂_one] using this

/-- Connected pairs have connected first components. -/
theorem fst_congr (e : Connected R Δ.ctx (.sig A B) s t) :
    Connected R Δ.ctx A (.fst s) (.fst t) := by
  obtain ⟨r, hr⟩ := e
  have hr : Δ.Has r _ := hr
  obtain ⟨hP, hs, _⟩ := hr.regular.2.id_inv
  obtain ⟨hA, hB⟩ := hP.sig_inv
  have hv := Hom.end_ok hs
  have hs' := Has.wk₂ hs hs
  have hP' := hv.regular.2
  have w : ∀ {t : Tm S}, (Δ.path hs).Has t (Exp.sig A B).wk.wk →
      (Δ.path hs).Has (.fst t) A.wk.wk := fun ht =>
    have h := ht.regular.2.sig_inv
    .fst h.1 h.2 ht
  have := Connected.along (T := A.wk.wk) (s := .fst s.wk.wk) (t := .fst (.var 1)) hr hs
    (w hs') (w hv) (by
      simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
      exact .self (.fst hA hB hs))
  simpa only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using this

/-- Every term of a pair type is a pair. -/
theorem pair_eta (hs : Δ.Has s (.sig A B)) :
    Connected R Δ.ctx (.sig A B) (.pair B (.fst s) (.snd s)) s :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  ⟨_, .pairEta hA hB hs⟩

theorem fst_pair (hB : Derivable R (ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (hb : Δ.Has b (B.subst (inst a))) : Connected R Δ.ctx A (.fst (.pair B a b)) a :=
  ⟨_, .fstBeta ha.regular.2 hB ha hb⟩

theorem Has.fst₂ (hs : Δ.Has s (.sig A B)) : Δ.Has (.fst s) A :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  .fst hA hB hs

theorem Has.snd₂ (hs : Δ.Has s (.sig A B)) : Δ.Has (.snd s) (B.subst (inst (.fst s))) :=
  let ⟨hA, hB⟩ := hs.regular.2.sig_inv
  .snd hA hB hs

end World

/-! ## Contractible types -/

/-- The type of the families of paths from `z` to every point of `Z`. -/
def Ty.rays (Z : Ty S) (z : Tm S) : Ty S := .pi Z (.id Z.wk z.wk (.var 0))

/-- The type of a point of `Z` with a path from it to every point. -/
def Ty.contr (Z : Ty S) : Ty S := .sig Z (Ty.rays Z.wk (.var 0))

@[simp] theorem Ty.rays_subst (Z : Ty S) (z : Tm S) (σ : Nat → Tm S) :
    Exp.subst (Ty.rays Z z) σ = Ty.rays (Z.subst σ) (z.subst σ) := by
  simp only [Ty.rays, Exp.subst, wk_subst_lift]; rfl

@[simp] theorem Ty.contr_subst (Z : Ty S) (σ : Nat → Tm S) :
    Exp.subst (Ty.contr Z) σ = Ty.contr (Z.subst σ) := by
  simp only [Ty.contr, Exp.subst, wk_subst_lift, Ty.rays_subst]; rfl

namespace World

theorem rays_ty (hF : S.Functions) (hz : Δ.Has z Z) : Derivable R (ty Δ.ctx (Ty.rays Z z)) :=
  have hZ := hz.regular.2
  .pi hF hZ (.id (hZ.wk_ty (Δ.more hZ).ok) (Has.more hz hZ) (more_var hZ))

theorem contr_ty (hF : S.Functions) (hZ : Derivable R (ty Δ.ctx Z)) :
    Derivable R (ty Δ.ctx (Ty.contr Z)) := .sig hZ (rays_ty (Δ := Δ.more hZ) hF (more_var hZ))

theorem Has.ray (hc : Δ.Has c (Ty.rays Z z)) (hw : Δ.Has w Z) :
    Δ.Has (.app c w) (.id Z z w) := by
  have := Has.ap hc hw
  simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this

theorem Has.contr_snd (hs : Δ.Has s (Ty.contr Z)) : Δ.Has (.snd s) (Ty.rays Z (.fst s)) := by
  have := Has.snd₂ hs
  simpa only [Ty.rays_subst, Exp.subst, Exp.wk_inst, inst_zero] using this

theorem Has.rays_wk₂ (hc : Δ.Has c (Ty.rays Z z)) (hu : Δ.Has u X) :
    (Δ.path hu).Has c.wk.wk (Ty.rays Z.wk.wk z.wk.wk) := by
  have := Has.wk₂ hc hu
  rwa [← Hom.subst_back (Ty.rays Z z) hu, Ty.rays_subst, Hom.subst_back, Hom.subst_back] at this

/-- In a type with paths from one point to every point, parallel paths from the point are
connected. -/
theorem ray_path (hc : Δ.Has c (Ty.rays Z z)) (hq : Δ.Has q (.id Z z w)) :
    Connected R Δ.ctx (.id Z z w) q
      (Tm.trans Z z z w (Tm.symm Z z z (.app c z)) (.app c w)) := by
  have hz := hq.regular.2.id_inv.2.1
  have hc' := Has.rays_wk₂ hc hz
  have := Connected.along (s := .var 0) (t := Tm.trans Z.wk.wk z.wk.wk z.wk.wk (.var 1)
      (Tm.symm Z.wk.wk z.wk.wk z.wk.wk (.app c.wk.wk z.wk.wk)) (.app c.wk.wk (.var 1))) hq hz
    (Hom.path_ok hz) ((Has.symm₂ (Has.ray hc' (Has.wk₂ hz hz))).trans₂
      (Has.ray hc' (Hom.end_ok hz))) (by
      simp only [Tm.trans_subst, Tm.symm_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      exact (Connected.symm_trans₂ (Has.ray hc hz)).flip)
  simpa only [Tm.trans_subst, Tm.symm_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
    using this

/-- Two families of paths from one point to every point are connected. -/
theorem rays_unique (hc : Δ.Has c (Ty.rays Z z)) (hc' : Δ.Has c' (Ty.rays Z z)) :
    Connected R Δ.ctx (Ty.rays Z z) c c' := by
  have hZ := hc.regular.2.pi_inv.2.1
  have m : ∀ {c : Tm S}, Δ.Has c (Ty.rays Z z) →
      (Δ.more hZ).Has c.wk (Ty.rays Z.wk z.wk) := fun h => by
    have := Has.more h hZ
    rwa [← subst_drop (Ty.rays Z z) hZ, Ty.rays_subst, subst_drop, subst_drop] at this
  have hx := more_var hZ
  exact fn_ext hc hc' hZ ((ray_path (m hc) (Has.ray (m hc) hx)).then
    (ray_path (m hc) (Has.ray (m hc') hx)).flip)

/-- **Contractions are unique**, up to a path. -/
theorem contr_unique (hs : Δ.Has s (Ty.contr Z)) (ht : Δ.Has t (Ty.contr Z)) :
    Connected R Δ.ctx (Ty.contr Z) s t := by
  obtain ⟨hZ, hB⟩ := hs.regular.2.sig_inv
  have hF := hB.pi_inv.1
  have hz := Has.fst₂ hs
  have hp := Has.ray (Has.contr_snd hs) (Has.fst₂ ht)
  -- the family of paths moves with the point
  have hv := Hom.end_ok hz
  obtain ⟨C, hC, e⟩ := exists_over hz (T := Ty.rays Z.wk.wk (.var 1)) (rays_ty hF hv)
    (t := .snd s) (by
      simp only [Ty.rays_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one]
      exact Has.contr_snd hs)
  have o := pair_over hB hp hz (c := C) (by
    simp only [Ty.rays_subst, Exp.subst, inst_zero, wk_subst_lift, Exp.wk_inst, Hom.subst_back,
      lift_zero]
    exact hC)
  have hC' := hC.sub (Hom.at hz hp)
  change Δ.Has _ (Exp.subst _ (inst₂ _ _)) at hC'
  simp only [Ty.rays_subst, Exp.wk_wk_inst₂, Exp.subst, inst₂_one] at hC' e
  have fix : ∀ {z b b' : Tm S}, Δ.Has z Z → Connected R Δ.ctx (Ty.rays Z z) b b' →
      Connected R Δ.ctx (Ty.contr Z) (.pair (Ty.rays Z.wk (.var 0)) z b)
        (.pair (Ty.rays Z.wk (.var 0)) z b') := fun hz e => pair_congr hB hz (by
    simpa only [Ty.rays_subst, Exp.wk_inst, Exp.subst, inst_zero] using e)
  exact (((pair_eta hs).flip.then (fix hz e.flip)).then o).then
    ((fix (Has.fst₂ ht) (rays_unique hC' (Has.contr_snd ht))).then (pair_eta ht))

end World

/-! ## Functions with contractible fibres -/

/-- The type of the paths from `f x` to `y`, for a new variable `x`. -/
def Ty.over (B : Ty S) (f y : Tm S) : Ty S := .id B.wk (.app f.wk (.var 0)) y.wk

/-- The fibre of `f` at `y`: the points `x` with a path from `f x` to `y`. -/
def Ty.fibre (A B : Ty S) (f y : Tm S) : Ty S := .sig A (Ty.over B f y)

/-- The type that says that every fibre of `f` is contractible. -/
def Ty.isEquiv (A B : Ty S) (f : Tm S) : Ty S :=
  .pi B (Ty.contr (Ty.fibre A.wk B.wk f.wk (.var 0)))

@[simp] theorem Ty.over_subst (B : Ty S) (f y : Tm S) (σ : Nat → Tm S) :
    Exp.subst (Ty.over B f y) (lift σ) = Ty.over (B.subst σ) (f.subst σ) (y.subst σ) := by
  simp only [Ty.over, Exp.subst, wk_subst_lift]; rfl

@[simp] theorem Ty.over_inst (B : Ty S) (f y x : Tm S) :
    Exp.subst (Ty.over B f y) (inst x) = .id B (.app f x) y := by
  simp only [Ty.over, Exp.subst, Exp.wk_inst, inst_zero]

@[simp] theorem Ty.fibre_subst (A B : Ty S) (f y : Tm S) (σ : Nat → Tm S) :
    Exp.subst (Ty.fibre A B f y) σ = Ty.fibre (A.subst σ) (B.subst σ) (f.subst σ) (y.subst σ) := by
  simp only [Ty.fibre, Exp.subst, Ty.over_subst]

@[simp] theorem Ty.isEquiv_subst (A B : Ty S) (f : Tm S) (σ : Nat → Tm S) :
    Exp.subst (Ty.isEquiv A B f) σ = Ty.isEquiv (A.subst σ) (B.subst σ) (f.subst σ) := by
  simp only [Ty.isEquiv, Exp.subst, Ty.contr_subst, Ty.fibre_subst, wk_subst_lift]; rfl

theorem Ty.isEquiv_wk (A B : Ty S) (f : Tm S) :
    (Ty.isEquiv A B f).wk = Ty.isEquiv A.wk B.wk f.wk := by
  simp only [Exp.wk, Exp.ren_eq_subst, Ty.isEquiv_subst]

namespace World

theorem Has.arr_more (hf : Δ.Has f (Ty.arr A B)) (hT : Derivable R (ty Δ.ctx T)) :
    (Δ.more hT).Has f.wk (Ty.arr A.wk B.wk) := by
  have := Has.more hf hT
  rwa [Ty.arr_wk] at this

theorem Has.isEquiv_more (he : Δ.Has e (Ty.isEquiv A B f)) (hT : Derivable R (ty Δ.ctx T)) :
    (Δ.more hT).Has e.wk (Ty.isEquiv A.wk B.wk f.wk) := by
  have := Has.more he hT
  rwa [Ty.isEquiv_wk] at this

theorem over_ty (hf : Δ.Has f (Ty.arr A B)) (hy : Δ.Has y B) :
    Derivable R (ty (A :: Δ.ctx) (Ty.over B f y)) :=
  have hA := hf.regular.2.pi_inv.2.1
  have h := Has.arr_app (Has.arr_more hf hA) (more_var hA)
  .id h.regular.2 h (Has.more hy hA)

theorem fibre_ty (hf : Δ.Has f (Ty.arr A B)) (hy : Δ.Has y B) :
    Derivable R (ty Δ.ctx (Ty.fibre A B f y)) := .sig hf.regular.2.pi_inv.2.1 (over_ty hf hy)

theorem isEquiv_ty (hf : Δ.Has f (Ty.arr A B)) (hB : Derivable R (ty Δ.ctx B)) :
    Derivable R (ty Δ.ctx (Ty.isEquiv A B f)) :=
  have hF := hf.regular.2.pi_inv.1
  .pi hF hB (contr_ty (Δ := Δ.more hB) hF (fibre_ty (Has.arr_more hf hB) (more_var hB)))

theorem Has.fibre_at (he : Δ.Has e (Ty.isEquiv A B f)) (hy : Δ.Has y B) :
    Δ.Has (.app e y) (Ty.contr (Ty.fibre A B f y)) := by
  have := Has.ap he hy
  simpa only [Ty.contr_subst, Ty.fibre_subst, Exp.wk_inst, Exp.subst, inst_zero] using this

/-- **Contractible fibres hold in one way only**, up to a path. -/
theorem isEquiv_unique (he : Δ.Has e (Ty.isEquiv A B f)) (he' : Δ.Has e' (Ty.isEquiv A B f)) :
    Connected R Δ.ctx (Ty.isEquiv A B f) e e' := by
  have hB := he.regular.2.pi_inv.2.1
  have hy := more_var hB
  exact fn_ext he he' hB (contr_unique (Has.fibre_at (Has.isEquiv_more he hB) hy)
    (Has.fibre_at (Has.isEquiv_more he' hB) hy))

theorem Has.fibre_pair (hf : Δ.Has f (Ty.arr A B)) (hx : Δ.Has x A)
    (hq : Δ.Has q (.id B (.app f x) y)) :
    Δ.Has (.pair (Ty.over B f y) x q) (Ty.fibre A B f y) :=
  .pair hx.regular.2 (over_ty hf hq.regular.2.id_inv.2.2) hx (by
    rw [Ty.over_inst]; exact hq)

/-- The point that a coherent inverse gives in a fibre has a path to every point `(x, q)`. -/
theorem Inverse.fibre_path (H : Δ.Inverse A B f g h k) (hx : Δ.Has x A)
    (hq : Δ.Has q (.id B (.app f x) y)) : Connected R Δ.ctx (Ty.fibre A B f y)
      (.pair (Ty.over B f y) (.app g y) (.app k y)) (.pair (Ty.over B f y) x q) := by
  have hf := H.fn
  have hfx := Has.arr_app hf hx
  have hhx := Has.ret_app H.left hx
  have hgx := hhx.regular.2.id_inv.2.1
  have hkx := Has.ret_app H.right hfx
  have hf₂ := Has.wk₂ hf hfx
  have hg₂ := Has.wk₂ H.inv hfx
  have hk₂ := Has.wk₂ H.right hfx
  have hv := Hom.end_ok hfx
  rw [Ty.arr_wk₂] at hf₂ hg₂
  rw [Ty.ret_wk₂] at hk₂
  have start : Connected R Δ.ctx (Ty.fibre A B f (.app f x))
      (.pair (Ty.over B f (.app f x)) (.app g (.app f x)) (.app k (.app f x)))
      (.pair (Ty.over B f (.app f x)) x (.refl (.app f x))) := by
    -- move `(g (f x), k (f x))` along `h x`
    have hf' := Has.wk₂ hf hgx
    rw [Ty.arr_wk₂] at hf'
    have hc := (Has.symm₂ (Has.cong hf' (Hom.path_ok hgx))).trans₂ (Has.wk₂ hkx hgx)
    have o := pair_over (over_ty hf hfx) hhx hgx (c := Tm.trans B.wk.wk (.app f.wk.wk (.var 1))
      (.app f.wk.wk (Exp.app g (.app f x)).wk.wk) (Exp.app f x).wk.wk
      (Tm.symm B.wk.wk (.app f.wk.wk (Exp.app g (.app f x)).wk.wk) (.app f.wk.wk (.var 1))
        (Tm.cong B.wk.wk f.wk.wk (Exp.app g (.app f x)).wk.wk (.var 1) (.var 0)))
      (Exp.app k (.app f x)).wk.wk) (by
        simp only [Ty.over_subst, Ty.over_inst, Hom.subst_back]; exact hc)
    simp only [Tm.trans_subst, Tm.symm_subst, Tm.cong_subst, Exp.subst, Exp.wk_wk_inst₂,
      inst₂_one, inst₂_zero] at o
    have hkr := (Has.symm₂ (Has.cong hf (.refl hgx.regular.2 hgx))).trans₂ hkx
    have e₁ : Connected R Δ.ctx _ (.app k (.app f x)) _ :=
      ((Connected.trans₂ ((Connected.symm₂ (.cong_refl hf hgx)).then
        (.symm_refl₂ (Has.arr_app hf hgx))) (.self hkx)).then (.refl_trans₂ hkx)).flip
    have e₂ := (Connected.trans₂ (.symm₂ (H.app hx).flip) (.self hkx)).then (.symm_trans₂ hkx)
    exact ((pair_congr (over_ty hf hfx) hgx (by rw [Ty.over_inst]; exact e₁)).then o).then
      (pair_congr (over_ty hf hfx) hx (by rw [Ty.over_inst]; exact e₂))
  have := Connected.along (T := Ty.fibre A.wk.wk B.wk.wk f.wk.wk (.var 1))
    (s := .pair (Ty.over B.wk.wk f.wk.wk (.var 1)) (.app g.wk.wk (.var 1)) (.app k.wk.wk (.var 1)))
    (t := .pair (Ty.over B.wk.wk f.wk.wk (.var 1)) x.wk.wk (.var 0)) hq hfx
    (.fibre_pair hf₂ (Has.arr_app hg₂ hv) (Has.ret_app hk₂ hv))
    (.fibre_pair hf₂ (Has.wk₂ hx hfx) (Hom.path_ok hfx)) (by
      simp only [Ty.fibre_subst, Ty.over_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
      exact start)
  simpa only [Ty.fibre_subst, Ty.over_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
    using this

/-- **A function with a coherent inverse has contractible fibres.** -/
theorem Inverse.exists_isEquiv (H : Δ.Inverse A B f g h k) :
    ∃ e, Δ.Has e (Ty.isEquiv A B f) := by
  have hF := H.functions
  have point : ∀ {Δ : World S R} {A B : Ty S} {f g h k y : Tm S}, Δ.Inverse A B f g h k →
      Δ.Has y B → ∃ s, Δ.Has s (Ty.contr (Ty.fibre A B f y)) := by
    intro Δ A B f g h k y H hy
    have hZ := fibre_ty H.fn hy
    have hz := Has.fibre_pair H.fn (Has.arr_app H.inv hy) (Has.ret_app H.right hy)
    have H' := H.more hZ
    have hw := more_var hZ
    have eZ : (Ty.fibre A B f y).wk = Ty.fibre A.wk B.wk f.wk y.wk := by
      rw [← subst_drop _ hZ, Ty.fibre_subst]; simp only [subst_drop]
    have ez : (Exp.pair (Ty.over B f y) (.app g y) (.app k y)).wk =
        .pair (Ty.over B.wk f.wk y.wk) (.app g.wk y.wk) (.app k.wk y.wk) := by
      rw [← subst_drop _ hZ]
      simp only [Exp.subst, subst_drop]
      rw [show (Hom.drop hZ).sub = fun i => .var (i + 1) from rfl, Ty.over_subst]
      simp only [← subst_drop _ hZ]; rfl
    rw [eZ] at hw
    have hs := Has.snd₂ hw
    rw [Ty.over_inst] at hs
    have e := (H'.fibre_path (Has.fst₂ hw) hs).then (pair_eta hw)
    rw [← ez, ← eZ] at e
    obtain ⟨m, hm⟩ := e
    have hF := H.functions
    have hr : Δ.Has (.lam (Ty.fibre A B f y) _ m) (Ty.rays (Ty.fibre A B f y) _) :=
      .lam hF hZ hm.regular.2 hm
    exact ⟨_, .pair hZ (rays_ty (Δ := Δ.more hZ) hF (more_var hZ)) hz (by
      simpa only [Ty.rays_subst, Exp.wk_inst, Exp.subst, inst_zero] using hr)⟩
  have hB := H.cod
  obtain ⟨s, hs⟩ := point (H.more hB) (more_var hB)
  exact ⟨_, .lam hF hB hs.regular.2 hs⟩

/-- **A function with contractible fibres has an inverse.** -/
theorem Has.exists_inverse (hf : Δ.Has f (Ty.arr A B)) (he : Δ.Has e (Ty.isEquiv A B f)) :
    ∃ g h k, Δ.Has g (Ty.arr B A) ∧ Δ.Has h (Ty.ret A f g) ∧ Δ.Has k (Ty.ret B g f) := by
  obtain ⟨hF, hA, -⟩ := hf.regular.2.pi_inv
  have hB := he.regular.2.pi_inv.2.1
  have hG : (Δ.more hB).Has (.fst (.fst (.app e.wk (.var 0)))) A.wk :=
    Has.fst₂ (Has.fst₂ (Has.fibre_at (Has.isEquiv_more he hB) (more_var hB)))
  let g : Tm S := .lam B A.wk (.fst (.fst (.app e.wk (.var 0))))
  have hg : Δ.Has g (Ty.arr B A) := .lam hF hB hG.regular.2 hG
  have val : ∀ {T : Ty S} {y : Tm S} (hT : Derivable R (ty Δ.ctx T)), (Δ.more hT).Has y B.wk →
      Connected R (Δ.more hT).ctx A.wk (.app g.wk y) (.fst (.fst (.app e.wk y))) := by
    intro T y hT hy
    have hB' := hB.wk_ty (Δ.more hT).ok
    have hG' : ((Δ.more hT).more (A := B.wk) hB').Has (.fst (.fst (.app e.wk.wk (.var 0))))
        A.wk.wk :=
      Has.fst₂ (Has.fst₂ (Has.fibre_at (Has.isEquiv_more (Has.isEquiv_more he hT) hB')
        (more_var (Δ := Δ.more hT) hB')))
    have := lam_app (Δ := Δ.more hT) hF hB' hG' hy
    have w : g.wk = .lam B.wk A.wk.wk (.fst (.fst (.app e.wk.wk (.var 0)))) := by
      rw [← subst_drop _ hT]
      simp only [g, Exp.subst, wk_subst_lift, subst_drop]; rfl
    rw [w]
    simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this
  -- the paths from `f (g y)` to `y`
  obtain ⟨k, hk⟩ : ∃ k, (Δ.more hB).Has k (.id B.wk (.app f.wk (.app g.wk (.var 0))) (.var 0)) := by
    have hy := more_var hB
    obtain ⟨q, hq⟩ := val hB hy
    have hs := Has.snd₂ (Has.fst₂ (Has.fibre_at (Has.isEquiv_more he hB) hy))
    rw [Ty.over_inst] at hs
    exact ⟨_, (Has.cong (Has.arr_more hf hB) hq).trans₂ hs⟩
  -- the paths from `g (f x)` to `x`
  obtain ⟨h, hh⟩ : ∃ h, (Δ.more hA).Has h (.id A.wk (.app g.wk (.app f.wk (.var 0))) (.var 0)) := by
    have hx := more_var hA
    have hf' := Has.arr_more hf hA
    have hfx := Has.arr_app hf' hx
    have hs := Has.fibre_at (Has.isEquiv_more he hA) hfx
    have hr : (Δ.more hA).Has (.refl (.app f.wk (.var 0))) _ := .refl hfx.regular.2 hfx
    have c := Has.ray (Has.contr_snd hs) (Has.fibre_pair hf' hx hr)
    exact ((val hA hfx).then (fst_congr ⟨_, c⟩)).then (fst_pair (over_ty hf' hfx) hx (by
      rw [Ty.over_inst]; exact hr))
  exact ⟨g, _, _, hg, .lam hF hA hh.regular.2 hh, .lam hF hB hk.regular.2 hk⟩

end World

end ComputationalPaths.DependentPath
