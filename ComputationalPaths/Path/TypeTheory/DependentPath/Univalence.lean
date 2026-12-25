/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ContractibleFibres

/-!
# Univalence

In a calculus with functions and a universe, `ua` turns a function with an inverse into a path
between codes, and `uaBeta` says that transport along this path applies the function.  This is
all of univalence: up to connection, and in every context, the paths from `a` to `b` are the
functions from `el a` to `el b` that have an inverse.  Neither the value rule for extensionality
nor the rule that types with a code are sets is needed.

* `univ_connected_iff`: **two paths between codes are connected exactly when their transports
  are**, at a variable of type `el a`.
* `univ_connected_refl_iff`: so a loop at a code is trivial exactly when its transport fixes a
  variable.
* `exists_connected_ua`: every path between codes is connected to a path `ua`, whose function
  is the transport along the given path.
* `ua_connected_iff`: two paths `ua` are connected exactly when their functions are.  The
  inverses and the paths that show that they are inverses make no difference.

The proof does not compare inverses.  To find a path between two inverses of one function that
carries one family of paths to the other, `World.Inverse.exists_path` uses one of these two rules.
The proof uses contractible fibres instead.  They hold in one way only (`World.isEquiv_unique`),
and they give an inverse (`World.Has.exists_inverse`).  So there is a function `u` in the calculus
that takes a code `b`, a function `f` from `el a` to `el b` and a term that says that the fibres of
`f` are contractible, and gives a path from `a` to `b` (`World.exists_ofFibres`).  This path
depends on `f` only (`World.app₃_eq`).  For the transport along a path `p` it is some fixed loop
`c` followed by `p`: by path induction it is enough to check this for `refl a`, where it holds by
the choice of `c`.  So `p` is determined by its transport (`World.connected_of_transportFn`).

The variable matters.  The theorem does not say that a loop is trivial if its transport fixes
all closed elements.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R}
variable {X : Ty S} {a b e e' f f₁ g g₁ h h' h₁ k k' k₁ p q r u x : Tm S}

/-! ## Univalence paths of functions with coherent inverses -/

theorem World.Inverse.ua (hU : S.Universe) (ha : Δ.Has a .univ) (hb : Δ.Has b .univ)
    (H : Δ.Inverse (.el a) (.el b) f g h k) : Δ.Has (.ua a b f g h k) (.id .univ a b) :=
  .ua hU H.functions ha hb H.fn H.inv H.left H.right

theorem el_hasCode (a : Tm S) : (Exp.el a).HasCode := trivial

theorem World.univ_wk₂ {t T : Tm S} {X : Ty S} (ht : Δ.Has t .univ) (hu : Δ.Has T X) :
    (Δ.path hu).Has t.wk.wk .univ := Has.wk₂ ht hu

/-- Connected families of paths give connected univalence paths. -/
theorem World.Inverse.ua_congr (hU : S.Universe) (ha : Δ.Has a .univ) (hb : Δ.Has b .univ)
    (H : Δ.Inverse (.el a) (.el b) f g h k)
    (e : Connected R Δ.ctx (Ty.ret (.el a) f g) h h')
    (e' : Connected R Δ.ctx (Ty.ret (.el b) g f) k k') :
    Connected R Δ.ctx (.id .univ a b) (.ua a b f g h k) (.ua a b f g h' k') := by
  have hF := H.functions
  have hh' := e.has.2
  have first : Connected R Δ.ctx (.id .univ a b) (.ua a b f g h k) (.ua a b f g h' k) := by
    obtain ⟨r, hr⟩ := e
    have hf := Has.wk₂ H.fn H.left
    have hg := Has.wk₂ H.inv H.left
    have hh := Has.wk₂ H.left H.left
    have hk := Has.wk₂ H.right H.left
    have hv := Hom.end_ok H.left
    rw [Ty.arr_wk₂] at hf hg
    rw [Ty.ret_wk₂] at hh hk hv
    have := Connected.along (s := .ua a.wk.wk b.wk.wk f.wk.wk g.wk.wk h.wk.wk k.wk.wk)
      (t := .ua a.wk.wk b.wk.wk f.wk.wk g.wk.wk (.var 1) k.wk.wk) hr H.left
      (.ua hU hF (univ_wk₂ ha H.left) (univ_wk₂ hb H.left) hf hg hh hk)
      (.ua hU hF (univ_wk₂ ha H.left) (univ_wk₂ hb H.left) hf hg hv hk) (by
        simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
        exact .self (H.ua hU ha hb))
    simpa only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using this
  refine first.then ?_
  obtain ⟨r, hr⟩ := e'
  have hf := Has.wk₂ H.fn H.right
  have hg := Has.wk₂ H.inv H.right
  have hh := Has.wk₂ hh' H.right
  have hk := Has.wk₂ H.right H.right
  have hv := Hom.end_ok H.right
  rw [Ty.arr_wk₂] at hf hg
  rw [Ty.ret_wk₂] at hh hk hv
  have := Connected.along (s := .ua a.wk.wk b.wk.wk f.wk.wk g.wk.wk h'.wk.wk k.wk.wk)
    (t := .ua a.wk.wk b.wk.wk f.wk.wk g.wk.wk h'.wk.wk (.var 1)) hr H.right
    (.ua hU hF (univ_wk₂ ha H.right) (univ_wk₂ hb H.right) hf hg hh hk)
    (.ua hU hF (univ_wk₂ ha H.right) (univ_wk₂ hb H.right) hf hg hh hv) (by
      simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
      exact .self (.ua hU hF ha hb H.fn H.inv hh' H.right))
  simpa only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using this

/-- Changing the inverse along a path does not change the univalence path. -/
theorem World.Inverse.ua_along_inv (hU : S.Universe) (ha : Δ.Has a .univ) (hb : Δ.Has b .univ)
    (H : Δ.Inverse (.el a) (.el b) f g h k) (hr : Δ.Has r (.id (Ty.arr (.el b) (.el a)) g g₁)) :
    Connected R Δ.ctx (.id .univ a b)
      (.ua a b f g₁ (Tm.leftAlong (.el a) f g g₁ r h) (Tm.rightAlong (.el b) f g g₁ r k))
      (.ua a b f g h k) := by
  have hF := H.functions
  have hf := Has.wk₂ H.fn H.inv
  have hh := Has.wk₂ H.left H.inv
  have hk := Has.wk₂ H.right H.inv
  have hv := Hom.end_ok H.inv
  have hq := Hom.path_ok H.inv
  rw [Ty.arr_wk₂] at hf hv hq
  rw [Ty.ret_wk₂] at hh hk
  have := Connected.along (s := .ua a.wk.wk b.wk.wk f.wk.wk (.var 1)
      (Tm.leftAlong (Exp.el a).wk.wk f.wk.wk g.wk.wk (.var 1) (.var 0) h.wk.wk)
      (Tm.rightAlong (Exp.el b).wk.wk f.wk.wk g.wk.wk (.var 1) (.var 0) k.wk.wk))
    (t := (Exp.ua a b f g h k).wk.wk) hr H.inv
    (.ua hU hF (univ_wk₂ ha H.inv) (univ_wk₂ hb H.inv) hf hv (Has.leftAlong hf hq hh)
      (Has.rightAlong hf hq hk)) (Has.wk₂ (H.ua hU ha hb) H.inv) (by
      simp only [Exp.subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, inst₂_one,
        inst₂_zero]
      exact ((H.congr (leftAlong_refl H.fn H.inv H.left).flip
        (rightAlong_refl H.fn H.inv H.right).flip).ua_congr hU ha hb
        (leftAlong_refl H.fn H.inv H.left) (rightAlong_refl H.fn H.inv H.right)))
  simpa only [Exp.subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, inst₂_one,
    inst₂_zero] using this

/-- Changing the function along a path does not change the univalence path. -/
theorem World.Inverse.ua_along_fn (hU : S.Universe) (ha : Δ.Has a .univ) (hb : Δ.Has b .univ)
    (H : Δ.Inverse (.el a) (.el b) f g h k) (hr : Δ.Has r (.id (Ty.arr (.el a) (.el b)) f f₁)) :
    Connected R Δ.ctx (.id .univ a b)
      (.ua a b f₁ g (Tm.rightAlong (.el a) g f f₁ r h) (Tm.leftAlong (.el b) g f f₁ r k))
      (.ua a b f g h k) := by
  have hF := H.functions
  have hg := Has.wk₂ H.inv H.fn
  have hh := Has.wk₂ H.left H.fn
  have hk := Has.wk₂ H.right H.fn
  have hv := Hom.end_ok H.fn
  have hq := Hom.path_ok H.fn
  rw [Ty.arr_wk₂] at hg hv hq
  rw [Ty.ret_wk₂] at hh hk
  have := Connected.along (s := .ua a.wk.wk b.wk.wk (.var 1) g.wk.wk
      (Tm.rightAlong (Exp.el a).wk.wk g.wk.wk f.wk.wk (.var 1) (.var 0) h.wk.wk)
      (Tm.leftAlong (Exp.el b).wk.wk g.wk.wk f.wk.wk (.var 1) (.var 0) k.wk.wk))
    (t := (Exp.ua a b f g h k).wk.wk) hr H.fn
    (.ua hU hF (univ_wk₂ ha H.fn) (univ_wk₂ hb H.fn) hv hg (Has.rightAlong hg hq hh)
      (Has.leftAlong hg hq hk)) (Has.wk₂ (H.ua hU ha hb) H.fn) (by
      simp only [Exp.subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, inst₂_one,
        inst₂_zero]
      exact ((H.congr (rightAlong_refl H.inv H.fn H.left).flip
        (leftAlong_refl H.inv H.fn H.right).flip).ua_congr hU ha hb
        (rightAlong_refl H.inv H.fn H.left) (leftAlong_refl H.inv H.fn H.right)))
  simpa only [Exp.subst, Tm.leftAlong_subst, Tm.rightAlong_subst, Exp.wk_wk_inst₂, inst₂_one,
    inst₂_zero] using this

/-! ## The transport function of a path between codes -/

/-- The function from `el a` to `el b` that transports along `p`. -/
def Tm.transportFn (a b p : Tm S) : Tm S :=
  .lam (.el a) (.el b.wk) (Tm.transport (.el (.var 0)) a.wk b.wk p.wk (.var 0))

@[simp] theorem Tm.transportFn_subst (a b p : Tm S) (σ : Nat → Tm S) :
    (Tm.transportFn a b p).subst σ = Tm.transportFn (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [Tm.transportFn, Exp.subst, Derivable.transport_subst, wk_subst_lift]; rfl

namespace World

theorem el_ty (hU : S.Universe) (ha : Δ.Has a .univ) : Derivable R (ty Δ.ctx (.el a)) := .el hU ha

theorem Has.transport_el (hU : S.Universe) (hp : Δ.Has p (.id .univ a b)) (hx : Δ.Has x (.el a)) :
    Δ.Has (Tm.transport (.el (.var 0)) a b p x) (.el b) :=
  let ⟨hV, ha, hb⟩ := hp.regular.2.id_inv
  .transport Δ.ok hV (.elVar hU Δ.ok) ha hb hp hx

theorem Has.transportFn (hU : S.Universe) (hF : S.Functions) (hp : Δ.Has p (.id .univ a b)) :
    Δ.Has (Tm.transportFn a b p) (Ty.arr (.el a) (.el b)) := by
  have hA := el_ty hU hp.regular.2.id_inv.2.1
  have := Has.transport_el hU (Has.more hp hA) (more_var hA)
  exact .lam hF hA this.regular.2 this

theorem transportFn_app (hU : S.Universe) (hF : S.Functions) (hp : Δ.Has p (.id .univ a b))
    (hx : Δ.Has x (.el a)) : Connected R Δ.ctx (.el b) (.app (Tm.transportFn a b p) x)
      (Tm.transport (.el (.var 0)) a b p x) := by
  have hA := el_ty hU hp.regular.2.id_inv.2.1
  have := lam_app hF hA (Has.transport_el hU (Has.more hp hA) (more_var hA)) hx
  simpa only [Tm.transportFn, Exp.subst, Derivable.transport_subst, Exp.wk_inst, inst_zero,
    lift_zero] using this

theorem transportFn_wk (hU : S.Universe) (ha : Δ.Has a .univ) :
    (Tm.transportFn a b p).wk = Tm.transportFn a.wk b.wk p.wk := by
  rw [← subst_drop _ (el_ty hU ha), Tm.transportFn_subst]
  simp only [subst_drop]

/-- The transport functions of two paths are connected when the values at a variable are. -/
theorem transportFn_congr (hU : S.Universe) (hF : S.Functions) (hp : Δ.Has p (.id .univ a b))
    (hq : Δ.Has q (.id .univ a b)) (ha : Δ.Has a .univ)
    (e : Connected R (Exp.el a :: Δ.ctx) (.el b.wk)
      (Tm.transport (.el (.var 0)) a.wk b.wk p.wk (.var 0))
      (Tm.transport (.el (.var 0)) a.wk b.wk q.wk (.var 0))) :
    Connected R Δ.ctx (Ty.arr (.el a) (.el b)) (Tm.transportFn a b p) (Tm.transportFn a b q) := by
  have hA := el_ty hU ha
  refine fn_ext (Has.transportFn hU hF hp) (Has.transportFn hU hF hq) hA ?_
  rw [transportFn_wk hU ha, transportFn_wk hU ha]
  exact ((transportFn_app hU hF (Has.more hp hA) (more_var hA)).then e).then
    (transportFn_app hU hF (Has.more hq hA) (more_var hA)).flip

/-- The transport function of `refl` is its own coherent inverse. -/
theorem exists_unit (hU : S.Universe) (hF : S.Functions) (ha : Δ.Has a .univ) :
    ∃ h, Δ.Inverse (.el a) (.el a) (Tm.transportFn a a (.refl a)) (Tm.transportFn a a (.refl a))
      h h := by
  have hr : Δ.Has (.refl a) (.id .univ a a) := .refl ha.regular.2 ha
  have hA := el_ty hU ha
  have hx := more_var hA
  have e : Connected R (Δ.more hA).ctx (.el a.wk)
      (.app (Tm.transportFn a a (.refl a)).wk (.var 0)) (.var 0) := by
    rw [transportFn_wk hU ha]
    exact (transportFn_app hU hF (Has.more hr hA) hx).then
      (.transport_refl (Δ.more hA).ok (Has.more ha hA).regular.2 (.elVar hU (Δ.more hA).ok)
        (Has.more ha hA) hx)
  obtain ⟨b, hb⟩ := e
  exact exists_self_inverse (Has.transportFn hU hF hr) (.lam hF hA hb.regular.2 hb)

/-- **An inverse along a path of codes.**  Let `f` be a function from `el a` to itself that is
connected to the transport along `refl a`, with a coherent inverse.  Then the transport along
`p` has a coherent inverse, and its univalence path is `p` after the one of `f`. -/
theorem Inverse.exists_transport (hU : S.Universe) (H : Δ.Inverse (.el a) (.el a) f g h k)
    (e : Connected R Δ.ctx (Ty.arr (.el a) (.el a)) f (Tm.transportFn a a (.refl a)))
    (hp : Δ.Has p (.id .univ a b)) : ∃ f₁ g₁ h₁ k₁, Δ.Inverse (.el a) (.el b) f₁ g₁ h₁ k₁ ∧
      Connected R Δ.ctx (Ty.arr (.el a) (.el b)) f₁ (Tm.transportFn a b p) ∧
      Connected R Δ.ctx (.id .univ a b) (.ua a b f₁ g₁ h₁ k₁)
        (Tm.trans .univ a a b (.ua a a f g h k) p) := by
  have hF := H.functions
  obtain ⟨hV, ha, hb⟩ := hp.regular.2.id_inv
  have ha' := univ_wk₂ ha ha
  have hv : (Δ.path ha).Has (.var 1) .univ := Hom.end_ok ha
  have hq : (Δ.path ha).Has (.var 0) (.id .univ a.wk.wk (.var 1)) := Hom.path_ok ha
  have arr_ty : ∀ {Δ : World S R} {A B : Ty S}, Derivable R (ty Δ.ctx A) →
      Derivable R (ty Δ.ctx B) → Derivable R (ty Δ.ctx (Ty.arr A B)) := fun {Δ} _ _ hA hB =>
    .pi hF hA (hB.wk_ty (Δ.ok.cons hA))
  -- the two functions
  obtain ⟨F, hFn, eF⟩ := exists_over ha (t := f) (arr_ty (el_ty hU ha') (el_ty hU hv)) (by
    simpa only [Ty.arr_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using H.fn)
  obtain ⟨G₁, hGn, eG⟩ := exists_over ha (t := g) (arr_ty (el_ty hU hv) (el_ty hU ha')) (by
    simpa only [Ty.arr_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using H.inv)
  simp only [Ty.arr_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at eF eG
  -- their paths at the start
  obtain ⟨s, hs⟩ := eF.flip
  obtain ⟨r, hr⟩ := eG.flip
  have H₁ := H.along_fn hs
  have H₂ := H₁.along_inv hr
  have u := (H₁.ua_along_inv hU ha ha hr).then (H.ua_along_fn hU ha ha hs)
  revert H₂ u
  generalize Tm.leftAlong _ _ _ _ r _ = h₂
  generalize Tm.rightAlong _ _ _ _ r _ = k₂
  intro H₂ u
  -- and along the path
  obtain ⟨L, hL, eL⟩ := exists_over ha (t := h₂) (ret_ty hFn hGn) (by
    simpa only [Ty.ret_subst, Exp.subst, Exp.wk_wk_inst₂] using H₂.left)
  obtain ⟨M, hM, eM⟩ := exists_over ha (t := k₂) (ret_ty hGn hFn) (by
    simpa only [Ty.ret_subst, Exp.subst, inst₂_one] using H₂.right)
  simp only [Ty.ret_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at eL eM
  have H₃ := H₂.congr eL.flip eM.flip
  have I : Δ.Inverse (.el a) (.el b) (F.subst (inst₂ b p)) (G₁.subst (inst₂ b p))
      (L.subst (inst₂ b p)) (M.subst (inst₂ b p)) := by
    have h₁ := hFn.sub (Hom.at ha hp)
    have h₂ := hGn.sub (Hom.at ha hp)
    have h₃ := hL.sub (Hom.at ha hp)
    have h₄ := hM.sub (Hom.at ha hp)
    have h₅ := exists_along hp ha (coh_ty hFn hL hM) (by
      simpa only [Ty.coh_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using H₃.coh)
    change Δ.Has _ (Exp.subst _ (inst₂ b p)) at h₁ h₂ h₃ h₄
    simp only [Ty.arr_subst, Ty.ret_subst, Ty.coh_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
      at h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  refine ⟨_, _, _, _, I, ?_, ?_⟩
  · have := Connected.along (s := F) (t := Tm.transportFn a.wk.wk (.var 1) (.var 0)) hp ha hFn
      (Has.transportFn hU hF hq) (by
        simp only [Ty.arr_subst, Tm.transportFn_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one,
          inst₂_zero]
        exact eF.then e)
    simpa only [Ty.arr_subst, Tm.transportFn_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one,
      inst₂_zero] using this
  · have c := H.ua hU ha ha
    have := Connected.along (s := .ua a.wk.wk (.var 1) F G₁ L M)
      (t := Tm.trans .univ a.wk.wk a.wk.wk (.var 1) (Exp.ua a a f g h k).wk.wk (.var 0)) hp ha
      (.ua hU hF ha' hv hFn hGn hL hM) (Has.trans₂ (Has.wk₂ c ha) hq) (by
        simp only [Tm.trans_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
        exact ((H₃.ua_congr hU ha ha eL eM).then u).then
          (Connected.trans_refl Δ.ok hV ha ha c).flip)
    simpa only [Tm.trans_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

/-- The value of the transport function of a univalence path. -/
theorem transportFn_ua (hU : S.Universe) (ha : Δ.Has a .univ) (hb : Δ.Has b .univ)
    (hf : Δ.Has f (Ty.arr (.el a) (.el b))) (hg : Δ.Has g (Ty.arr (.el b) (.el a)))
    (hh : Δ.Has h (Ty.ret (.el a) f g)) (hk : Δ.Has k (Ty.ret (.el b) g f)) :
    Connected R Δ.ctx (Ty.arr (.el a) (.el b)) (Tm.transportFn a b (.ua a b f g h k)) f := by
  have hF := hf.regular.2.pi_inv.1
  have hA := el_ty hU ha
  have hx := more_var hA
  have hp : Δ.Has (.ua a b f g h k) (.id .univ a b) := .ua hU hF ha hb hf hg hh hk
  have hf' := Has.more hf hA
  have hg' := Has.more hg hA
  have hh' := Has.more hh hA
  have hk' := Has.more hk hA
  rw [Ty.arr_wk] at hf' hg'
  rw [Ty.ret_wk] at hh' hk'
  refine fn_ext (Has.transportFn hU hF hp) hf hA ?_
  rw [transportFn_wk hU ha]
  exact (transportFn_app hU hF (Has.more hp hA) hx).then
    ⟨_, .uaBeta hU hF (Has.more ha hA) (Has.more hb hA) hf' hg' hh' hk' hx⟩

/-! ## A path from the contractible fibres of a function -/

/-- The type of the functions that turn a code `b` and a function from `el a` to `el b` with
contractible fibres into a path from `a` to `b`. -/
def _root_.ComputationalPaths.DependentPath.Ty.ofFibres (a : Tm S) : Ty S :=
  .pi .univ (.pi (Ty.arr (.el a.wk) (.el (.var 0)))
    (.pi (Ty.isEquiv (.el a.wk.wk) (.el (.var 1)) (.var 0)) (.id .univ a.wk.wk.wk (.var 2))))

@[simp] theorem _root_.ComputationalPaths.DependentPath.Ty.ofFibres_subst (a : Tm S)
    (σ : Nat → Tm S) : Exp.subst (Ty.ofFibres a) σ = Ty.ofFibres (a.subst σ) := by
  simp only [Ty.ofFibres, Exp.subst, Ty.arr_subst, Ty.isEquiv_subst, wk_subst_lift]; rfl

/-- Apply a term of type `Ty.ofFibres a`. -/
def _root_.ComputationalPaths.DependentPath.Tm.app₃ (u b f e : Tm S) : Tm S :=
  .app (.app (.app u b) f) e

/-- There is such a function. -/
theorem exists_ofFibres (hU : S.Universe) (hF : S.Functions) (ha : Δ.Has a .univ) :
    ∃ u, Δ.Has u (Ty.ofFibres a) := by
  have hV := ha.regular.2
  have ha₁ := Has.more ha hV
  have hb₁ := more_var hV
  have hM : Derivable R (ty (Δ.more hV).ctx (Ty.arr (.el a.wk) (.el (.var 0)))) :=
    .pi hF (el_ty hU ha₁) ((el_ty hU hb₁).wk_ty ((Δ.more hV).ok.cons (el_ty hU ha₁)))
  have ha₂ := Has.more ha₁ hM
  have hb₂ := Has.more hb₁ hM
  have hf₂ := more_var hM
  rw [Ty.arr_wk] at hf₂
  have hE := isEquiv_ty hf₂ (el_ty hU hb₂)
  have ha₃ := Has.more ha₂ hE
  have hb₃ := Has.more hb₂ hE
  have hf₃ := Has.arr_more hf₂ hE
  have he₃ := more_var hE
  rw [Ty.isEquiv_wk] at he₃
  obtain ⟨g, h, k, hg, hh, hk⟩ := hf₃.exists_inverse he₃
  have hu := Derivable.ua hU hF ha₃ hb₃ hf₃ hg hh hk
  have h₁ := Derivable.lam hF hE hu.regular.2 hu
  have h₂ := Derivable.lam hF hM h₁.regular.2 h₁
  exact ⟨_, .lam hF hV h₂.regular.2 h₂⟩

theorem Has.app₂ (hu : Δ.Has u (Ty.ofFibres a)) (hb : Δ.Has b .univ)
    (hf : Δ.Has f (Ty.arr (.el a) (.el b))) : Δ.Has (.app (.app u b) f)
      (.pi (Ty.isEquiv (.el a) (.el b) f) (.id .univ a.wk b.wk)) := by
  have h₁ := Has.ap hu hb
  simp only [Exp.subst] at h₁
  have h₂ := Has.ap h₁ (c := f) (by
    simpa only [Ty.arr_subst, Exp.subst, Exp.wk_inst, inst_zero] using hf)
  simpa only [Exp.subst, Ty.isEquiv_subst, wk_subst_lift, Exp.wk_inst, inst_zero, lift_zero,
    lift_succ] using h₂

theorem Has.app₃ (hu : Δ.Has u (Ty.ofFibres a)) (hb : Δ.Has b .univ)
    (hf : Δ.Has f (Ty.arr (.el a) (.el b))) (he : Δ.Has e (Ty.isEquiv (.el a) (.el b) f)) :
    Δ.Has (Tm.app₃ u b f e) (.id .univ a b) := by
  have := Has.ap (Has.app₂ hu hb hf) he
  simpa only [Tm.app₃, Exp.subst, Exp.wk_inst] using this

theorem Has.ofFibres_wk₂ (hu : Δ.Has u (Ty.ofFibres a)) (hx : Δ.Has x X) :
    (Δ.path hx).Has u.wk.wk (Ty.ofFibres a.wk.wk) := by
  have := Has.wk₂ hu hx
  rwa [← Hom.subst_back (Ty.ofFibres a) hx, Ty.ofFibres_subst, Hom.subst_back] at this

/-- The path depends on the function only, because contractible fibres hold in one way only. -/
theorem app₃_eq (hU : S.Universe) (hu : Δ.Has u (Ty.ofFibres a))
    (hb : Δ.Has b .univ) (he : Δ.Has e (Ty.isEquiv (.el a) (.el b) f))
    (he' : Δ.Has e' (Ty.isEquiv (.el a) (.el b) f₁))
    (r : Connected R Δ.ctx (Ty.arr (.el a) (.el b)) f f₁) :
    Connected R Δ.ctx (.id .univ a b) (Tm.app₃ u b f e) (Tm.app₃ u b f₁ e') := by
  obtain ⟨hf, hf₁⟩ := r.has
  obtain ⟨r, hr⟩ := r
  have hr : Δ.Has r _ := hr
  have congr : ∀ {f e e' : Tm S}, Δ.Has f (Ty.arr (.el a) (.el b)) →
      Connected R Δ.ctx (Ty.isEquiv (.el a) (.el b) f) e e' →
      Connected R Δ.ctx (.id .univ a b) (Tm.app₃ u b f e) (Tm.app₃ u b f e') := by
    intro f e e' hf d
    obtain ⟨he, he'⟩ := d.has
    obtain ⟨d, hd⟩ := d
    have hf' := Has.wk₂ hf he
    have hv := Hom.end_ok he
    rw [Ty.arr_wk₂] at hf'
    rw [← Hom.subst_back _ he, Ty.isEquiv_subst] at hv
    simp only [Hom.subst_back] at hv
    have := Connected.along (T := (Exp.id .univ a b).wk.wk) (s := (Tm.app₃ u b f e).wk.wk)
      (t := Tm.app₃ u.wk.wk b.wk.wk f.wk.wk (.var 1)) hd he (Has.wk₂ (Has.app₃ hu hb hf he) he)
      (Has.app₃ (Has.ofFibres_wk₂ hu he) (univ_wk₂ hb he) hf' hv) (by
        simp only [Tm.app₃, Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
        exact .self (Has.app₃ hu hb hf he))
    simpa only [Tm.app₃, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using this
  have hv := Hom.end_ok hf
  rw [Ty.arr_wk₂] at hv
  have hb' := univ_wk₂ hb hf
  obtain ⟨E, hE, d⟩ := exists_over hf (T := Ty.isEquiv (.el a.wk.wk) (.el b.wk.wk) (.var 1))
    (t := e) (isEquiv_ty hv (el_ty hU hb')) (by
      simpa only [Ty.isEquiv_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using he)
  have hE' := hE.sub (Hom.at hf hr)
  change Δ.Has _ (Exp.subst _ (inst₂ _ _)) at hE'
  simp only [Ty.isEquiv_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at d hE'
  have := Connected.along (T := (Exp.id .univ a b).wk.wk) (s := (Tm.app₃ u b f e).wk.wk)
    (t := Tm.app₃ u.wk.wk b.wk.wk (.var 1) E) hr hf (Has.wk₂ (Has.app₃ hu hb hf he) hf)
    (Has.app₃ (Has.ofFibres_wk₂ hu hf) hb' hv hE) (by
      simp only [Tm.app₃, Exp.subst, Exp.wk_wk_inst₂, inst₂_one]
      exact congr hf d.flip)
  simp only [Tm.app₃, Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at this
  exact this.then (congr hf₁ (isEquiv_unique hE' he'))

/-- **Paths between codes with connected transport functions are connected.** -/
theorem connected_of_transportFn (hU : S.Universe) (hF : S.Functions)
    (hp : Δ.Has p (.id .univ a b)) (hq : Δ.Has q (.id .univ a b))
    (e : Connected R Δ.ctx (Ty.arr (.el a) (.el b)) (Tm.transportFn a b p)
      (Tm.transportFn a b q)) : Connected R Δ.ctx (.id .univ a b) p q := by
  obtain ⟨hV, ha, hb⟩ := hp.regular.2.id_inv
  obtain ⟨u, hu⟩ := exists_ofFibres hU hF ha
  obtain ⟨_, H₀⟩ := exists_unit hU hF ha
  obtain ⟨e₀, he₀⟩ := H₀.exists_isEquiv
  have hc := Has.app₃ hu ha H₀.fn he₀
  -- the function gives `c` followed by `p` at the transport along `p`
  have key : ∀ {p : Tm S}, Δ.Has p (.id .univ a b) → ∃ e,
      Δ.Has e (Ty.isEquiv (.el a) (.el b) (Tm.transportFn a b p)) ∧
      Connected R Δ.ctx (.id .univ a b) (Tm.app₃ u b (Tm.transportFn a b p) e)
        (Tm.trans .univ a a b (Tm.app₃ u a (Tm.transportFn a a (.refl a)) e₀) p) := by
    intro p hp
    have ha' := univ_wk₂ ha ha
    have hv : (Δ.path ha).Has (.var 1) .univ := Hom.end_ok ha
    have hq : (Δ.path ha).Has (.var 0) (.id .univ a.wk.wk (.var 1)) := Hom.path_ok ha
    have ht := Has.transportFn hU hF hq
    obtain ⟨E, hE, d⟩ := exists_over ha (t := e₀)
      (T := Ty.isEquiv (.el a.wk.wk) (.el (.var 1)) (Tm.transportFn a.wk.wk (.var 1) (.var 0)))
      (isEquiv_ty ht (el_ty hU hv)) (by
        simpa only [Ty.isEquiv_subst, Tm.transportFn_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one,
          inst₂_zero] using he₀)
    have hE' := hE.sub (Hom.at ha hp)
    change Δ.Has _ (Exp.subst _ (inst₂ _ _)) at hE'
    simp only [Ty.isEquiv_subst, Tm.transportFn_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one,
      inst₂_zero] at d hE'
    refine ⟨E.subst (inst₂ b p), hE', ?_⟩
    have := Connected.along (s := Tm.app₃ u.wk.wk (.var 1)
        (Tm.transportFn a.wk.wk (.var 1) (.var 0)) E)
      (t := Tm.trans .univ a.wk.wk a.wk.wk (.var 1)
        (Tm.app₃ u a (Tm.transportFn a a (.refl a)) e₀).wk.wk (.var 0)) hp ha
      (Has.app₃ (Has.ofFibres_wk₂ hu ha) hv ht hE) (Has.trans₂ (Has.wk₂ hc ha) hq) (by
        simp only [Tm.trans_subst, Exp.wk_wk_inst₂]
        simp only [Tm.app₃, Tm.transportFn_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one,
          inst₂_zero]
        exact (app₃_eq hU hu ha d.has.1 he₀ (.self H₀.fn)).then (.flip (.trans_refl₂ hc)))
    simp only [Tm.trans_subst, Exp.wk_wk_inst₂] at this
    simpa only [Tm.app₃, Tm.transportFn_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one,
      inst₂_zero] using this
  obtain ⟨_, he, k₁⟩ := key hp
  obtain ⟨_, he', k₂⟩ := key hq
  have t := (k₁.flip.then (app₃_eq hU hu hb he he' e)).then k₂
  -- remove `c`
  have hc' := Has.symm₂ hc
  have cancel : ∀ {p : Tm S}, Δ.Has p (.id .univ a b) → Connected R Δ.ctx (.id .univ a b)
      (Tm.trans .univ a a b (Tm.symm .univ a a (Tm.app₃ u a (Tm.transportFn a a (.refl a)) e₀))
        (Tm.trans .univ a a b (Tm.app₃ u a (Tm.transportFn a a (.refl a)) e₀) p)) p := fun hp =>
    ((Connected.assoc₂ hc' hc hp).flip.then (.trans₂ (.symm_trans₂ hc) (.self hp))).then
      (.refl_trans₂ hp)
  exact ((cancel hp).flip.then (.trans₂ (.self hc') t)).then (cancel hq)

/-- **The univalence path depends on the function only.** -/
theorem Inverse.ua_eq (hU : S.Universe) (ha : Δ.Has a .univ)
    (hb : Δ.Has b .univ) (H : Δ.Inverse (.el a) (.el b) f g h k)
    (H₁ : Δ.Inverse (.el a) (.el b) f₁ g₁ h₁ k₁)
    (e : Connected R Δ.ctx (Ty.arr (.el a) (.el b)) f f₁) :
    Connected R Δ.ctx (.id .univ a b) (.ua a b f g h k) (.ua a b f₁ g₁ h₁ k₁) :=
  connected_of_transportFn hU H.functions (H.ua hU ha hb) (H₁.ua hU ha hb)
    (((transportFn_ua hU ha hb H.fn H.inv H.left H.right).then e).then
      (transportFn_ua hU ha hb H₁.fn H₁.inv H₁.left H₁.right).flip)

/-- **Every path between codes is a univalence path**, up to connection, of a function that is
connected to the transport along it. -/
theorem exists_ua (hU : S.Universe) (hF : S.Functions)
    (hp : Δ.Has p (.id .univ a b)) : ∃ f g h k, Δ.Inverse (.el a) (.el b) f g h k ∧
      Connected R Δ.ctx (Ty.arr (.el a) (.el b)) f (Tm.transportFn a b p) ∧
      Connected R Δ.ctx (.id .univ a b) (.ua a b f g h k) p := by
  obtain ⟨_, ha, hb⟩ := hp.regular.2.id_inv
  obtain ⟨_, H₀⟩ := exists_unit hU hF ha
  obtain ⟨f, g, h, k, H, e, _⟩ := H₀.exists_transport hU (.self H₀.fn) hp
  exact ⟨f, g, h, k, H, e, connected_of_transportFn hU hF (H.ua hU ha hb) hp
    ((transportFn_ua hU ha hb H.fn H.inv H.left H.right).then e)⟩

end World

/-! ## Univalence -/

section Main

variable {Γ : Ctx S} (hU : S.Universe) (hF : S.Functions)
include hU hF

/-- **Univalence: a path between codes is determined by its transport.**  In every context, two
paths from `a` to `b` in the universe are connected exactly when they transport a variable
of type `el a` to connected elements of `el b`. -/
theorem univ_connected_iff (hp : Derivable R (tm Γ p (.id .univ a b)))
    (hq : Derivable R (tm Γ q (.id .univ a b))) :
    Connected R Γ (.id .univ a b) p q ↔ Connected R (.el a :: Γ) (.el b.wk)
      (Tm.transport (.el (.var 0)) a.wk b.wk p.wk (.var 0))
      (Tm.transport (.el (.var 0)) a.wk b.wk q.wk (.var 0)) := by
  let Δ : World S R := ⟨Γ, hp.regular.1⟩
  have hp' : Δ.Has p (.id .univ a b) := hp
  have hq' : Δ.Has q (.id .univ a b) := hq
  obtain ⟨_, ha, hb⟩ := hp'.regular.2.id_inv
  constructor
  · rintro ⟨r, hr⟩
    have hA : Derivable R (ty Δ.ctx (.el a)) := el_ty hU ha
    have hr' : Δ.Has r (.id (.id .univ a b) p q) := hr
    exact Connected.transport_congr (Δ.more hA).ok (Has.more ha hA).regular.2
      (.elVar hU (Δ.more hA).ok) (Has.more ha hA) (Has.more hb hA) (Has.more hp' hA)
      (Has.more hq' hA) (more_var hA) ⟨_, Has.more hr' hA⟩
  · exact fun e => connected_of_transportFn hU hF hp' hq'
      (transportFn_congr hU hF hp' hq' ha e)

/-- A loop at a code is connected to `refl` exactly when its transport fixes a variable. -/
theorem univ_connected_refl_iff (hp : Derivable R (tm Γ p (.id .univ a a))) :
    Connected R Γ (.id .univ a a) p (.refl a) ↔ Connected R (.el a :: Γ) (.el a.wk)
      (Tm.transport (.el (.var 0)) a.wk a.wk p.wk (.var 0)) (.var 0) := by
  let Δ : World S R := ⟨Γ, hp.regular.1⟩
  have hp' : Δ.Has p (.id .univ a a) := hp
  obtain ⟨hV, ha, _⟩ := hp'.regular.2.id_inv
  have hA : Derivable R (ty Δ.ctx (.el a)) := el_ty hU ha
  have t : Connected R (Δ.more hA).ctx (.el a.wk)
      (Tm.transport (.el (.var 0)) a.wk a.wk (.refl a.wk) (.var 0)) (.var 0) :=
    .transport_refl (Δ.more hA).ok (Has.more ha hA).regular.2 (.elVar hU (Δ.more hA).ok)
      (Has.more ha hA) (more_var hA)
  refine (univ_connected_iff hU hF hp (.refl hV ha)).trans ⟨fun e => ?_, fun e => ?_⟩
  · exact Connected.then (Δ := Δ.more hA) e t
  · exact Connected.then (Δ := Δ.more hA) e t.flip

/-- **Every path between codes comes from a function with an inverse**, and the function is the
transport along the path. -/
theorem exists_connected_ua (hp : Derivable R (tm Γ p (.id .univ a b))) :
    ∃ f g h k, Derivable R (tm Γ (.ua a b f g h k) (.id .univ a b)) ∧
      Connected R Γ (.maps a b) f (Tm.transportFn a b p) ∧
      Connected R Γ (.id .univ a b) (.ua a b f g h k) p := by
  let Δ : World S R := ⟨Γ, hp.regular.1⟩
  have hp' : Δ.Has p (.id .univ a b) := hp
  obtain ⟨_, ha, hb⟩ := hp'.regular.2.id_inv
  obtain ⟨f, g, h, k, H, e, u⟩ := exists_ua hU hF hp'
  exact ⟨f, g, h, k, H.ua hU ha hb, e, u⟩

/-- **Univalence paths are connected exactly when their functions are.**  The inverses and the
paths that show that they are inverses make no difference. -/
theorem ua_connected_iff (hf : Derivable R (tm Γ f (.maps a b)))
    (hg : Derivable R (tm Γ g (.maps b a))) (hh : Derivable R (tm Γ h (.retract a f g)))
    (hk : Derivable R (tm Γ k (.retract b g f))) (hf₁ : Derivable R (tm Γ f₁ (.maps a b)))
    (hg₁ : Derivable R (tm Γ g₁ (.maps b a))) (hh₁ : Derivable R (tm Γ h₁ (.retract a f₁ g₁)))
    (hk₁ : Derivable R (tm Γ k₁ (.retract b g₁ f₁))) (ha : Derivable R (tm Γ a .univ))
    (hb : Derivable R (tm Γ b .univ)) :
    Connected R Γ (.id .univ a b) (.ua a b f g h k) (.ua a b f₁ g₁ h₁ k₁) ↔
      Connected R Γ (.maps a b) f f₁ := by
  let Δ : World S R := ⟨Γ, ha.regular.1⟩
  have hA : Derivable R (ty Δ.ctx (.el a)) := el_ty hU ha
  have value : ∀ {f g h k : Tm S}, Δ.Has f (Ty.arr (.el a) (.el b)) →
      Δ.Has g (Ty.arr (.el b) (.el a)) → Δ.Has h (Ty.ret (.el a) f g) →
      Δ.Has k (Ty.ret (.el b) g f) → Connected R (Δ.more hA).ctx (.el b.wk)
        (Tm.transport (.el (.var 0)) a.wk b.wk (Exp.ua a b f g h k).wk (.var 0))
        (.app f.wk (.var 0)) := by
    intro f g h k hf hg hh hk
    have hf' := Has.more hf hA
    have hg' := Has.more hg hA
    have hh' := Has.more hh hA
    have hk' := Has.more hk hA
    rw [Ty.arr_wk] at hf' hg'
    rw [Ty.ret_wk] at hh' hk'
    exact ⟨_, .uaBeta hU hF (Has.more ha hA) (Has.more hb hA) hf' hg' hh' hk' (more_var hA)⟩
  have v := value hf hg hh hk
  have v₁ := value hf₁ hg₁ hh₁ hk₁
  refine (univ_connected_iff hU hF (.ua hU hF ha hb hf hg hh hk)
    (.ua hU hF ha hb hf₁ hg₁ hh₁ hk₁)).trans ⟨fun e => ?_, fun e => ?_⟩
  · exact fn_ext (Δ := Δ) hf hf₁ hA ((v.flip.then e).then v₁)
  · have := Connected.sub (Δ := Δ) e (Hom.drop hA)
    simp only [subst_drop] at this
    change Connected R (Δ.more hA).ctx (Ty.arr (.el a) (.el b)).wk _ _ at this
    rw [Ty.arr_wk] at this
    have w := Connected.fn_app this (more_var hA)
    rw [Exp.wk_inst] at w
    exact (v.then w).then v₁.flip

end Main

end ComputationalPaths.DependentPath
