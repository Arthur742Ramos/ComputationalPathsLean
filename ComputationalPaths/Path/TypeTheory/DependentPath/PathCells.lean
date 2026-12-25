/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldPaths

/-!
# The groupoid laws as terms

`Laws.lean` proves that some path connects the two sides of each groupoid law.  Here each law has
an explicit term, defined by path induction.

* `Tm.compL`, `Tm.compR`: composition with a fixed path on the left or on the right, applied to a
  path between paths.
* `Tm.compI`: inversion applied to a path between paths.
* `Tm.runit`, `Tm.lunit`, `Tm.assoc`, `Tm.rinv`, `Tm.linv`: the terms of the laws.  For each there
  is a typing lemma, a substitution lemma, and a lemma for its value at `refl`.
* `Connected.natural`: a family of paths between two terms with one variable is natural.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {A X Y Z : Ty S}
variable {a b c d f g h k m p p' q q' r s t x y z : Tm S}

/-! ## Naturality -/

/-- The identity term sends a path to itself. -/
theorem Connected.ap_id (hq : Δ.Has q (.id Y y z)) :
    Connected R Δ.ctx (.id Y y z) (Tm.ap Y (.var 0) y z q) q := by
  have hy : Δ.Has y Y := hq.regular.2.id_inv.2.1
  have hY := hy.regular.2
  have h₂ := Hom.path_ok hy
  simp only [← Hom.subst_back _ hy] at h₂
  have hY' := hY.subStable _ _ (Δ.path hy).ok (Hom.back hy).ok
  have := along hq hy (World.Has.ap₁ (hY := hY') hY' (more_var hY') h₂) h₂ (by
    simp only [Tm.ap_subst, Exp.subst, back_inst₂, inst₂_one, inst₂_zero, inst_zero, lift_zero]
    exact .ap_refl (hY := hY) hY (more_var hY) hy)
  simpa only [Tm.ap_subst, Exp.subst, inst_subst₁, back_inst₂, inst₂_one, inst₂_zero, inst_zero,
    lift_zero] using this

theorem after_inst {i : Kind} (k : Exp S i) (f y : Tm S) :
    (k.subst (cons f fun i => .var (i + 1))).subst (inst y) =
      k.subst (inst (f.subst (inst y))) := by
  rw [Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem after_lift {i : Kind} (k : Exp S i) (f : Tm S) (σ : Nat → Tm S) :
    (k.subst (cons f fun i => .var (i + 1))).subst (lift σ) =
      (k.subst (lift σ)).subst (cons (f.subst (lift σ)) fun i => .var (i + 1)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Exp.ren_eq_subst _ _).trans (wk_subst_cons _ _ _).symm

/-- A term with one variable, put after another one. -/
theorem World.Has.after {hY : Derivable R (ty Δ.ctx Y)} {hZ : Derivable R (ty Δ.ctx Z)}
    (hf : (Δ.more hY).Has f Z.wk) (hk : (Δ.more hZ).Has k X.wk) :
    (Δ.more hY).Has (k.subst (cons f fun i => .var (i + 1))) X.wk := by
  have e : ∀ {i : Kind} (t : Exp S i), (t.subst fun j => .var (j + 1)) = t.wk := fun t => by
    rw [Exp.wk, Exp.ren_eq_subst]
  have := hk.subStable _ _ (Δ.more hY).ok ((Hom.drop hY).ok.cons (a := f) (by
    change (Δ.more hY).Has f (Z.subst fun j => .var (j + 1))
    rwa [e]))
  rw [wk_subst_cons] at this
  rwa [show X.subst (Hom.drop hY).sub = X.wk from e X] at this

/-- Terms can be put one after the other. -/
theorem Connected.ap_comp {hY : Derivable R (ty Δ.ctx Y)} {hZ : Derivable R (ty Δ.ctx Z)}
    (hX : Derivable R (ty Δ.ctx X)) (hk : (Δ.more hZ).Has k X.wk) (hf : (Δ.more hY).Has f Z.wk)
    (hq : Δ.Has q (.id Y y z)) :
    Connected R Δ.ctx
      (.id X (k.subst (inst (f.subst (inst y)))) (k.subst (inst (f.subst (inst z)))))
      (Tm.ap X k (f.subst (inst y)) (f.subst (inst z)) (Tm.ap Z f y z q))
      (Tm.ap X (k.subst (cons f fun i => .var (i + 1))) y z q) := by
  have hy : Δ.Has y Y := hq.regular.2.id_inv.2.1
  have h₂ := Hom.path_ok hy
  simp only [← Hom.subst_back _ hy] at h₂
  have hkf := World.Has.after hf hk
  have hZ' := hZ.subStable _ _ (Δ.path hy).ok (Hom.back hy).ok
  have h₁ := World.Has.ap_over hZ hf hy h₂
  have h₃ := World.Has.ap_over hX hkf hy h₂
  simp only [after_lift, after_inst] at h₃
  have := along hq hy (World.Has.ap_over (hY := hZ) hX hk hy h₁) h₃ (by
    simp only [Tm.ap_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift, inst₂_one,
      inst₂_zero, after_lift]
    exact ((ap_congr hX hk (.ap_refl hZ hf hy)).then (.ap_refl hX hk (hf.at₁ hy))).then
      (after_inst k f y ▸ Connected.ap_refl hX hkf hy).flip)
  simpa only [Tm.ap_subst, Exp.subst, inst_subst₁, back_inst₂, back_inst₂_lift, inst₂_one,
      inst₂_zero, after_lift] using this

/-- **A family of paths is natural.** -/
theorem Connected.natural {hY : Derivable R (ty Δ.ctx Y)} (hX : Derivable R (ty Δ.ctx X))
    (hf : (Δ.more hY).Has f X.wk) (hg : (Δ.more hY).Has g X.wk)
    (hm : (Δ.more hY).Has m (.id X.wk f g)) (hq : Δ.Has q (.id Y y z)) :
    Connected R Δ.ctx (.id X (f.subst (inst y)) (g.subst (inst z)))
      (Tm.trans X (f.subst (inst y)) (f.subst (inst z)) (g.subst (inst z)) (Tm.ap X f y z q)
        (m.subst (inst z)))
      (Tm.trans X (f.subst (inst y)) (g.subst (inst y)) (g.subst (inst z)) (m.subst (inst y))
        (Tm.ap X g y z q)) := by
  have hy : Δ.Has y Y := hq.regular.2.id_inv.2.1
  have hc := (Δ.path hy).ok
  have e := Square.of_family (k := .var 0) hX (more_var hX) hy (hf.wk_tm hc) (hg.wk_tm hc)
    (hm.wk_tm hc) hq
  simp only [Square, Exp.wk_inst₂, Exp.subst, inst_zero] at e
  have hz := hq.regular.2.id_inv.2.2
  have hm' := Derivable.inst_tm Δ.ok hm hz
  simp only [Exp.subst, Exp.wk_inst] at hm'
  have hfq := World.Has.ap₁ hX hf hq
  exact (Connected.trans₂ (Connected.ap_id hfq) (.self hm')).flip.then e

/-! ## Composition with a fixed path -/

namespace Tm

theorem trans_wk (A : Ty S) (a b c p q : Tm S) :
    (trans A a b c p q).wk = trans A.wk a.wk b.wk c.wk p.wk q.wk := by
  simp only [Exp.wk, Exp.ren_eq_subst, trans_subst]

/-- Composition with `p` on the left, as a term with one variable. -/
def onL (A : Ty S) (a b c p : Tm S) : Tm S := trans A.wk a.wk b.wk c.wk p.wk (.var 0)

/-- Composition with `q` on the right, as a term with one variable. -/
def onR (A : Ty S) (a b c q : Tm S) : Tm S := trans A.wk a.wk b.wk c.wk (.var 0) q.wk

/-- Composition of `p` with a path `s` from `q` to `q'`. -/
def compL (A : Ty S) (a b c p q q' s : Tm S) : Tm S := ap (.id A a c) (onL A a b c p) q q' s

/-- Composition of a path `s` from `p` to `p'` with `q`. -/
def compR (A : Ty S) (a b c q p p' s : Tm S) : Tm S := ap (.id A a c) (onR A a b c q) p p' s

/-- Inversion, as a term with one variable. -/
def onI (A : Ty S) (a b : Tm S) : Tm S := symm A.wk a.wk b.wk (.var 0)

/-- The inverse of a path `s` from `p` to `p'`. -/
def compI (A : Ty S) (a b p p' s : Tm S) : Tm S := ap (.id A b a) (onI A a b) p p' s

@[simp] theorem onI_inst (A : Ty S) (a b p : Tm S) :
    (onI A a b).subst (inst p) = symm A a b p := by
  simp only [onI, symm_subst, Exp.wk_inst, Exp.subst, inst_zero]

@[simp] theorem compI_subst (A : Ty S) (a b p p' s : Tm S) (σ : Nat → Tm S) :
    (compI A a b p p' s).subst σ = compI (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ)
      (p'.subst σ) (s.subst σ) := by
  simp only [compI, ap_subst, onI, symm_subst, wk_subst_lift, Exp.subst, lift_zero]

@[simp] theorem onL_inst (A : Ty S) (a b c p q : Tm S) :
    (onL A a b c p).subst (inst q) = trans A a b c p q := by
  simp only [onL, trans_subst, Exp.wk_inst, Exp.subst, inst_zero]

@[simp] theorem onR_inst (A : Ty S) (a b c p q : Tm S) :
    (onR A a b c q).subst (inst p) = trans A a b c p q := by
  simp only [onR, trans_subst, Exp.wk_inst, Exp.subst, inst_zero]

@[simp] theorem onL_subst (A : Ty S) (a b c p : Tm S) (σ : Nat → Tm S) :
    (onL A a b c p).subst (lift σ) =
      onL (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) (p.subst σ) := by
  simp only [onL, trans_subst, wk_subst_lift, Exp.subst, lift_zero]

@[simp] theorem onR_subst (A : Ty S) (a b c q : Tm S) (σ : Nat → Tm S) :
    (onR A a b c q).subst (lift σ) =
      onR (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) (q.subst σ) := by
  simp only [onR, trans_subst, wk_subst_lift, Exp.subst, lift_zero]

@[simp] theorem compL_subst (A : Ty S) (a b c p q q' s : Tm S) (σ : Nat → Tm S) :
    (compL A a b c p q q' s).subst σ = compL (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ)
      (p.subst σ) (q.subst σ) (q'.subst σ) (s.subst σ) := by
  simp only [compL, ap_subst, onL_subst, Exp.subst]

@[simp] theorem compR_subst (A : Ty S) (a b c q p p' s : Tm S) (σ : Nat → Tm S) :
    (compR A a b c q p p' s).subst σ = compR (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ)
      (q.subst σ) (p.subst σ) (p'.subst σ) (s.subst σ) := by
  simp only [compR, ap_subst, onR_subst, Exp.subst]

/-! ## The laws -/

/-- The path from `p ⬝ refl b` to `p`. -/
def runit (A : Ty S) (a b p : Tm S) : Tm S := .jBeta (.id A.wk.wk a.wk.wk (.var 1)) b p

/-- The path from `(refl a)⁻¹` to `refl a`. -/
def srefl (A : Ty S) (a : Tm S) : Tm S := .jBeta (.id A.wk.wk (.var 1) a.wk.wk) a (.refl a)

/-- The path from `refl a ⬝ p` to `p`. -/
def lunit (A : Ty S) (a b p : Tm S) : Tm S :=
  .J (.id (.id A.wk.wk a.wk.wk (.var 1))
      (trans A.wk.wk a.wk.wk a.wk.wk (.var 1) (.refl a.wk.wk) (.var 0)) (.var 0))
    a (runit A a a (.refl a)) b p

/-- The path from `(p ⬝ q) ⬝ r` to `p ⬝ (q ⬝ r)`, for `r = refl c`. -/
def assocRefl (A : Ty S) (a b c p q : Tm S) : Tm S :=
  trans (.id A a c) (trans A a c c (trans A a b c p q) (.refl c)) (trans A a b c p q)
    (trans A a b c p (trans A b c c q (.refl c))) (runit A a c (trans A a b c p q))
    (symm (.id A a c) (trans A a b c p (trans A b c c q (.refl c))) (trans A a b c p q)
      (compL A a b c p (trans A b c c q (.refl c)) q (runit A b c q)))

/-- The path from `(p ⬝ q) ⬝ r` to `p ⬝ (q ⬝ r)`. -/
def assoc (A : Ty S) (a b c d p q r : Tm S) : Tm S :=
  .J (.id (.id A.wk.wk a.wk.wk (.var 1))
      (trans A.wk.wk a.wk.wk c.wk.wk (.var 1) (trans A.wk.wk a.wk.wk b.wk.wk c.wk.wk p.wk.wk
        q.wk.wk) (.var 0))
      (trans A.wk.wk a.wk.wk b.wk.wk (.var 1) p.wk.wk
        (trans A.wk.wk b.wk.wk c.wk.wk (.var 1) q.wk.wk (.var 0))))
    c (assocRefl A a b c p q) d r

/-- The path from `p ⬝ p⁻¹` to `refl a`, for `p = refl a`. -/
def rinvRefl (A : Ty S) (a : Tm S) : Tm S :=
  trans (.id A a a) (trans A a a a (.refl a) (symm A a a (.refl a)))
    (trans A a a a (.refl a) (.refl a)) (.refl a)
    (compL A a a a (.refl a) (symm A a a (.refl a)) (.refl a) (srefl A a)) (runit A a a (.refl a))

/-- The path from `p ⬝ p⁻¹` to `refl a`. -/
def rinv (A : Ty S) (a b p : Tm S) : Tm S :=
  .J (.id (.id A.wk.wk a.wk.wk a.wk.wk) (trans A.wk.wk a.wk.wk (.var 1) a.wk.wk (.var 0)
      (symm A.wk.wk a.wk.wk (.var 1) (.var 0))) (.refl a.wk.wk))
    a (rinvRefl A a) b p

/-- The path from `p⁻¹ ⬝ p` to `refl b`, for `p = refl a`. -/
def linvRefl (A : Ty S) (a : Tm S) : Tm S :=
  trans (.id A a a) (trans A a a a (symm A a a (.refl a)) (.refl a)) (symm A a a (.refl a))
    (.refl a) (runit A a a (symm A a a (.refl a))) (srefl A a)

/-- The path from `p⁻¹ ⬝ p` to `refl b`. -/
def linv (A : Ty S) (a b p : Tm S) : Tm S :=
  .J (.id (.id A.wk.wk (.var 1) (.var 1)) (trans A.wk.wk (.var 1) a.wk.wk (.var 1)
      (symm A.wk.wk a.wk.wk (.var 1) (.var 0)) (.var 0)) (.refl (.var 1)))
    a (linvRefl A a) b p

section Subst

variable (A : Ty S) (a b c d p q r : Tm S) (σ : Nat → Tm S)

@[simp] theorem runit_subst : (runit A a b p).subst σ =
    runit (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [runit, Exp.subst, wk_subst_lift, lift_succ, lift_zero]; rfl

@[simp] theorem srefl_subst : (srefl A a).subst σ = srefl (A.subst σ) (a.subst σ) := by
  simp only [srefl, Exp.subst, wk_subst_lift, lift_succ, lift_zero]; rfl

@[simp] theorem lunit_subst : (lunit A a b p).subst σ =
    lunit (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [lunit, Exp.subst, trans_subst, runit_subst, wk_subst_lift, lift_succ, lift_zero]; rfl

@[simp] theorem assocRefl_subst : (assocRefl A a b c p q).subst σ =
    assocRefl (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) (p.subst σ) (q.subst σ) := by
  simp only [assocRefl, trans_subst, symm_subst, runit_subst, compL_subst, Exp.subst]

@[simp] theorem assoc_subst : (assoc A a b c d p q r).subst σ =
    assoc (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) (d.subst σ) (p.subst σ) (q.subst σ)
      (r.subst σ) := by
  simp only [assoc, Exp.subst, trans_subst, assocRefl_subst, wk_subst_lift, lift_succ, lift_zero]
  rfl

@[simp] theorem rinvRefl_subst : (rinvRefl A a).subst σ = rinvRefl (A.subst σ) (a.subst σ) := by
  simp only [rinvRefl, trans_subst, symm_subst, runit_subst, srefl_subst, compL_subst, Exp.subst]

@[simp] theorem rinv_subst : (rinv A a b p).subst σ =
    rinv (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [rinv, Exp.subst, trans_subst, symm_subst, rinvRefl_subst, wk_subst_lift, lift_succ,
    lift_zero]
  rfl

@[simp] theorem linvRefl_subst : (linvRefl A a).subst σ = linvRefl (A.subst σ) (a.subst σ) := by
  simp only [linvRefl, trans_subst, symm_subst, runit_subst, srefl_subst, Exp.subst]

@[simp] theorem linv_subst : (linv A a b p).subst σ =
    linv (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [linv, Exp.subst, trans_subst, symm_subst, linvRefl_subst, wk_subst_lift, lift_succ,
    lift_zero]
  rfl

end Subst

end Tm

/-! ## The terms are typed -/

namespace World.Has

theorem onL (hp : Δ.Has p (.id A a b)) (hY : Derivable R (ty Δ.ctx (.id A b c))) :
    (Δ.more hY).Has (Tm.onL A a b c p) (Exp.id A a c).wk := by
  have hv := more_var hY
  have := (hp.more hY).trans₂ (A := A.wk) (a := a.wk) (b := b.wk) (x := c.wk) hv
  exact this

theorem onR (hq : Δ.Has q (.id A b c)) (hY : Derivable R (ty Δ.ctx (.id A a b))) :
    (Δ.more hY).Has (Tm.onR A a b c q) (Exp.id A a c).wk := by
  have hv := more_var hY
  exact trans₂ (A := A.wk) (a := a.wk) (b := b.wk) (x := c.wk) hv (hq.more hY)

theorem compL (hp : Δ.Has p (.id A a b)) (hs : Δ.Has s (.id (.id A b c) q q')) :
    Δ.Has (Tm.compL A a b c p q q' s) (.id (.id A a c) (Tm.trans A a b c p q)
      (Tm.trans A a b c p q')) := by
  obtain ⟨hY, hq, _⟩ := hs.regular.2.id_inv
  have := ap₁ (hp.trans₂ hq).regular.2 (hp.onL hY) hs
  simpa only [Tm.onL_inst, Tm.compL] using this

theorem compR (hq : Δ.Has q (.id A b c)) (hs : Δ.Has s (.id (.id A a b) p p')) :
    Δ.Has (Tm.compR A a b c q p p' s) (.id (.id A a c) (Tm.trans A a b c p q)
      (Tm.trans A a b c p' q)) := by
  obtain ⟨hY, hp, _⟩ := hs.regular.2.id_inv
  have := ap₁ (Has.trans₂ hp hq).regular.2 (hq.onR hY) hs
  simpa only [Tm.onR_inst, Tm.compR] using this

theorem onI (hY : Derivable R (ty Δ.ctx (.id A a b))) :
    (Δ.more hY).Has (Tm.onI A a b) (Exp.id A b a).wk :=
  symm₂ (A := A.wk) (a := a.wk) (b := b.wk) (more_var hY)

theorem compI (hs : Δ.Has s (.id (.id A a b) p p')) :
    Δ.Has (Tm.compI A a b p p' s) (.id (.id A b a) (Tm.symm A a b p) (Tm.symm A a b p')) := by
  obtain ⟨hY, hp, _⟩ := hs.regular.2.id_inv
  have := ap₁ (Has.symm₂ hp).regular.2 (onI hY) hs
  simp only [Tm.onI_inst] at this
  exact this

theorem refl₁ (ha : Δ.Has a A) : Δ.Has (.refl a) (.id A a a) := .refl ha.regular.2 ha

theorem runit (hp : Δ.Has p (.id A a b)) :
    Δ.Has (Tm.runit A a b p) (.id (.id A a b) (Tm.trans A a b b p (.refl b)) p) := by
  obtain ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  have := Derivable.jBeta hA hb (.id (.wk₂_ty Δ.ok hA hb hA) (.wk₂_tm Δ.ok hA hb ha)
    (.endVar Δ.ok hA hb)) (d := p) (by simpa [Exp.subst] using hp)
  simpa [Exp.subst, Tm.trans, Tm.runit] using this

theorem srefl (ha : Δ.Has a A) :
    Δ.Has (Tm.srefl A a) (.id (.id A a a) (Tm.symm A a a (.refl a)) (.refl a)) := by
  have hA := ha.regular.2
  have := Derivable.jBeta hA ha (.id (.wk₂_ty Δ.ok hA ha hA) (.endVar Δ.ok hA ha)
    (.wk₂_tm Δ.ok hA ha ha)) (d := .refl a) (by simpa [Exp.subst] using .refl hA ha)
  simpa [Exp.subst, Tm.symm, Tm.srefl] using this

/-- Path induction for a family of paths, with its value at `refl`. -/
theorem _root_.ComputationalPaths.DependentPath.World.exists_J {T : Ty S} {e u v : Tm S}
    (ha : Δ.Has a A) (hu : (Δ.path ha).Has u T) (hv : (Δ.path ha).Has v T)
    (he : Δ.Has e (.id (T.subst (inst₂ a (.refl a))) (u.subst (inst₂ a (.refl a)))
      (v.subst (inst₂ a (.refl a))))) :
    (∀ {b p}, Δ.Has p (.id A a b) → Δ.Has (.J (.id T u v) a e b p)
      (.id (T.subst (inst₂ b p)) (u.subst (inst₂ b p)) (v.subst (inst₂ b p)))) ∧
    Connected R Δ.ctx (.id (T.subst (inst₂ a (.refl a))) (u.subst (inst₂ a (.refl a)))
      (v.subst (inst₂ a (.refl a)))) (.J (.id T u v) a e a (.refl a)) e := by
  have hC := Derivable.id hu.regular.2 hu hv
  exact ⟨fun hp => .J ha.regular.2 ha hp.regular.2.id_inv.2.2 hp hC he,
    _, .jBeta ha.regular.2 ha hC he⟩

end World.Has

section Laws

private theorem lunit_spec (ha : Δ.Has a A) :
    (∀ {b p}, Δ.Has p (.id A a b) → Δ.Has (Tm.lunit A a b p)
      (.id (.id A a b) (Tm.trans A a a b (.refl a) p) p)) ∧
    Connected R Δ.ctx (.id (.id A a a) (Tm.trans A a a a (.refl a) (.refl a)) (.refl a))
      (Tm.lunit A a a (.refl a)) (Tm.runit A a a (.refl a)) := by
  have h₂ := Hom.path_ok ha
  have := World.exists_J ha (((ha.wk₂ ha).refl₁).trans₂ h₂) h₂ (e := Tm.runit A a a (.refl a))
    (by simpa [Exp.subst] using ha.refl₁.runit)
  simpa [Exp.subst, Tm.lunit] using this

private theorem assocRefl_ok (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c)) :
    Δ.Has (Tm.assocRefl A a b c p q) (.id (.id A a c)
      (Tm.trans A a c c (Tm.trans A a b c p q) (.refl c))
      (Tm.trans A a b c p (Tm.trans A b c c q (.refl c)))) :=
  (hp.trans₂ hq).runit.trans₂ (hp.compL hq.runit).symm₂

private theorem assoc_spec (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c)) :
    (∀ {d r}, Δ.Has r (.id A c d) → Δ.Has (Tm.assoc A a b c d p q r) (.id (.id A a d)
      (Tm.trans A a c d (Tm.trans A a b c p q) r) (Tm.trans A a b d p (Tm.trans A b c d q r)))) ∧
    Connected R Δ.ctx (.id (.id A a c) (Tm.trans A a c c (Tm.trans A a b c p q) (.refl c))
      (Tm.trans A a b c p (Tm.trans A b c c q (.refl c))))
      (Tm.assoc A a b c c p q (.refl c)) (Tm.assocRefl A a b c p q) := by
  have hc := hq.regular.2.id_inv.2.2
  have h₂ := Hom.path_ok hc
  have hp' := hp.wk₂ hc
  have hq' := hq.wk₂ hc
  have := World.exists_J hc ((hp'.trans₂ hq').trans₂ h₂) (hp'.trans₂ (hq'.trans₂ h₂))
    (e := Tm.assocRefl A a b c p q) (by simpa [Exp.subst] using assocRefl_ok hp hq)
  simpa [Exp.subst, Tm.assoc] using this

private theorem rinv_spec (ha : Δ.Has a A) :
    (∀ {b p}, Δ.Has p (.id A a b) → Δ.Has (Tm.rinv A a b p)
      (.id (.id A a a) (Tm.trans A a b a p (Tm.symm A a b p)) (.refl a))) ∧
    Connected R Δ.ctx (.id (.id A a a) (Tm.trans A a a a (.refl a) (Tm.symm A a a (.refl a)))
      (.refl a)) (Tm.rinv A a a (.refl a)) (Tm.rinvRefl A a) := by
  have h₂ := Hom.path_ok ha
  have := World.exists_J ha (h₂.trans₂ h₂.symm₂) (ha.wk₂ ha).refl₁ (e := Tm.rinvRefl A a)
    (by simpa [Exp.subst, Tm.rinvRefl] using (ha.refl₁.compL ha.srefl).trans₂ ha.refl₁.runit)
  simpa [Exp.subst, Tm.rinv] using this

private theorem linv_spec (ha : Δ.Has a A) :
    (∀ {b p}, Δ.Has p (.id A a b) → Δ.Has (Tm.linv A a b p)
      (.id (.id A b b) (Tm.trans A b a b (Tm.symm A a b p) p) (.refl b))) ∧
    Connected R Δ.ctx (.id (.id A a a) (Tm.trans A a a a (Tm.symm A a a (.refl a)) (.refl a))
      (.refl a)) (Tm.linv A a a (.refl a)) (Tm.linvRefl A a) := by
  have h₂ := Hom.path_ok ha
  have := World.exists_J ha (h₂.symm₂.trans₂ h₂) (Hom.end_ok ha).refl₁ (e := Tm.linvRefl A a)
    (by simpa [Exp.subst, Tm.linvRefl] using ha.refl₁.symm₂.runit.trans₂ ha.srefl)
  simpa [Exp.subst, Tm.linv] using this

end Laws

/-! ## The laws are natural -/

theorem World.Has.lunit (hp : Δ.Has p (.id A a b)) :
    Δ.Has (Tm.lunit A a b p) (.id (.id A a b) (Tm.trans A a a b (.refl a) p) p) :=
  (lunit_spec hp.regular.2.id_inv.2.1).1 hp

theorem World.Has.assoc (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c))
    (hr : Δ.Has r (.id A c d)) : Δ.Has (Tm.assoc A a b c d p q r) (.id (.id A a d)
      (Tm.trans A a c d (Tm.trans A a b c p q) r) (Tm.trans A a b d p (Tm.trans A b c d q r))) :=
  (assoc_spec hp hq).1 hr

theorem World.Has.rinv (hp : Δ.Has p (.id A a b)) : Δ.Has (Tm.rinv A a b p)
    (.id (.id A a a) (Tm.trans A a b a p (Tm.symm A a b p)) (.refl a)) :=
  (rinv_spec hp.regular.2.id_inv.2.1).1 hp

theorem World.Has.linv (hp : Δ.Has p (.id A a b)) : Δ.Has (Tm.linv A a b p)
    (.id (.id A b b) (Tm.trans A b a b (Tm.symm A a b p) p) (.refl b)) :=
  (linv_spec hp.regular.2.id_inv.2.1).1 hp

private theorem wk_after {i : Kind} (t : Exp S i) (f : Tm S) :
    t.wk.subst (cons f fun i => .var (i + 1)) = t.wk := by
  rw [wk_subst_cons, Exp.wk, Exp.ren_eq_subst]

namespace Connected

theorem lunit_refl (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id (.id A a a) (Tm.trans A a a a (.refl a) (.refl a)) (.refl a))
      (Tm.lunit A a a (.refl a)) (Tm.runit A a a (.refl a)) := (lunit_spec ha).2

theorem assoc_refl (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c)) :
    Connected R Δ.ctx (.id (.id A a c) (Tm.trans A a c c (Tm.trans A a b c p q) (.refl c))
      (Tm.trans A a b c p (Tm.trans A b c c q (.refl c))))
      (Tm.assoc A a b c c p q (.refl c)) (Tm.assocRefl A a b c p q) := (assoc_spec hp hq).2

theorem rinv_refl (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id (.id A a a) (Tm.trans A a a a (.refl a) (Tm.symm A a a (.refl a)))
      (.refl a)) (Tm.rinv A a a (.refl a)) (Tm.rinvRefl A a) := (rinv_spec ha).2

theorem linv_refl (ha : Δ.Has a A) :
    Connected R Δ.ctx (.id (.id A a a) (Tm.trans A a a a (Tm.symm A a a (.refl a)) (.refl a))
      (.refl a)) (Tm.linv A a a (.refl a)) (Tm.linvRefl A a) := (linv_spec ha).2

/-- `Connected.natural`, for a family of paths to the variable itself. -/
private theorem natural_id {hY : Derivable R (ty Δ.ctx Y)} (hf : (Δ.more hY).Has f Y.wk)
    (hm : (Δ.more hY).Has m (.id Y.wk f (.var 0))) (hq : Δ.Has q (.id Y y z)) :
    Connected R Δ.ctx (.id Y (f.subst (inst y)) z)
      (Tm.trans Y (f.subst (inst y)) (f.subst (inst z)) z (Tm.ap Y f y z q) (m.subst (inst z)))
      (Tm.trans Y (f.subst (inst y)) y z (m.subst (inst y)) q) := by
  have hm' := Derivable.inst_tm Δ.ok hm hq.regular.2.id_inv.2.1
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at hm'
  have := natural hY hf (more_var hY) hm hq
  simp only [Exp.subst, inst_zero] at this
  exact this.then (.trans₂ (.self hm') (.ap_id hq))

theorem runit_natural (ht : Δ.Has t (.id (.id A a b) p q)) :
    Connected R Δ.ctx (.id (.id A a b) (Tm.trans A a b b p (.refl b)) q)
      (Tm.trans (.id A a b) (Tm.trans A a b b p (.refl b)) (Tm.trans A a b b q (.refl b)) q
        (Tm.compR A a b b (.refl b) p q t) (Tm.runit A a b q))
      (Tm.trans (.id A a b) (Tm.trans A a b b p (.refl b)) p q (Tm.runit A a b p) t) := by
  obtain ⟨hY, hp, _⟩ := ht.regular.2.id_inv
  have hb : Δ.Has b A := hY.id_inv.2.2
  have hv := more_var hY
  have := natural_id (hb.refl₁.onR hY) (Has.runit (A := A.wk) (a := a.wk) (b := b.wk) hv) ht
  simp only [Tm.onR_inst, Tm.runit_subst, Exp.wk_inst, Exp.subst, inst_zero] at this
  exact this

theorem lunit_natural (ht : Δ.Has t (.id (.id A a b) p q)) :
    Connected R Δ.ctx (.id (.id A a b) (Tm.trans A a a b (.refl a) p) q)
      (Tm.trans (.id A a b) (Tm.trans A a a b (.refl a) p) (Tm.trans A a a b (.refl a) q) q
        (Tm.compL A a a b (.refl a) p q t) (Tm.lunit A a b q))
      (Tm.trans (.id A a b) (Tm.trans A a a b (.refl a) p) p q (Tm.lunit A a b p) t) := by
  obtain ⟨hY, hp, _⟩ := ht.regular.2.id_inv
  have ha : Δ.Has a A := hY.id_inv.2.1
  have hv := more_var hY
  have := natural_id (ha.refl₁.onL hY) (Has.lunit (A := A.wk) (a := a.wk) (b := b.wk) hv) ht
  simp only [Tm.onL_inst, Tm.lunit_subst, Exp.wk_inst, Exp.subst, inst_zero] at this
  exact this

/-- The two ways to compose two paths between paths side by side are connected. -/
theorem exchange (hs : Δ.Has s (.id (.id A a b) p p')) (ht : Δ.Has t (.id (.id A b c) q q')) :
    Connected R Δ.ctx (.id (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p' q'))
      (Tm.trans (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p q')
        (Tm.trans A a b c p' q') (Tm.compL A a b c p q q' t) (Tm.compR A a b c q' p p' s))
      (Tm.trans (.id A a c) (Tm.trans A a b c p q) (Tm.trans A a b c p' q)
        (Tm.trans A a b c p' q') (Tm.compR A a b c q p p' s) (Tm.compL A a b c p' q q' t)) := by
  obtain ⟨hY, hq, _⟩ := ht.regular.2.id_inv
  obtain ⟨_, hp, hp'⟩ := hs.regular.2.id_inv
  have hX := (Has.trans₂ hp hq).regular.2
  have hv := more_var hY
  have := natural hX (Has.onL hp hY) (Has.onL hp' hY)
    (Has.compR (A := A.wk) (a := a.wk) (b := b.wk) (c := c.wk) hv (Has.more hs hY)) ht
  simp only [Tm.onL_inst, Tm.compR_subst, Exp.wk_inst, Exp.subst, inst_zero] at this
  exact this

/-- Two terms with one variable applied to a path, one after the other. -/
private theorem ap_two {Z : Ty S} {hY : Derivable R (ty Δ.ctx Y)} {hZ : Derivable R (ty Δ.ctx Z)}
    (hX : Derivable R (ty Δ.ctx X)) (hk : (Δ.more hZ).Has k X.wk) (hf : (Δ.more hY).Has f Z.wk)
    (hq : Δ.Has q (.id Y y z)) (hu : f.subst (inst y) = u) (hv : f.subst (inst z) = v)
    (hh : k.subst (cons f fun i => .var (i + 1)) = h) :
    (Δ.more hY).Has h X.wk ∧ Connected R Δ.ctx (.id X (k.subst (inst u)) (k.subst (inst v)))
      (Tm.ap X h y z q) (Tm.ap X k u v (Tm.ap Z f y z q)) := by
  subst hu hv hh
  exact ⟨.after hf hk, (Connected.ap_comp hX hk hf hq).flip⟩

private theorem naturality {hY : Derivable R (ty Δ.ctx Y)} (hX : Derivable R (ty Δ.ctx X))
    (hf : (Δ.more hY).Has f X.wk) (hg : (Δ.more hY).Has g X.wk)
    (hm : (Δ.more hY).Has m (.id X.wk f g)) (hq : Δ.Has q (.id Y y z))
    (hx : f.subst (inst y) = x) (hx' : f.subst (inst z) = x') (hu : g.subst (inst y) = u)
    (hv : g.subst (inst z) = v) (h₀ : m.subst (inst y) = m₀) (h₁ : m.subst (inst z) = m₁)
    (e : Connected R Δ.ctx (.id X x x') (Tm.ap X f y z q) s)
    (e' : Connected R Δ.ctx (.id X u v) (Tm.ap X g y z q) t) :
    Connected R Δ.ctx (.id X x v) (Tm.trans X x x' v s m₁) (Tm.trans X x u v m₀ t) := by
  subst hx hx' hu hv h₀ h₁
  have hy := hq.regular.2.id_inv.2.1
  have hz := hq.regular.2.id_inv.2.2
  have k₀ := Derivable.inst_tm Δ.ok hm hy
  have k₁ := Derivable.inst_tm Δ.ok hm hz
  simp only [Exp.subst, Exp.wk_inst] at k₀ k₁
  exact ((Connected.trans₂ e (.self k₁)).flip.then (natural hX hf hg hm hq)).then
    (.trans₂ (.self k₀) e')

theorem assoc_natural_right (hp : Δ.Has p (.id A a b)) (hq : Δ.Has q (.id A b c))
    (ht : Δ.Has t (.id (.id A c d) r s)) :
    Connected R Δ.ctx (.id (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a b d p (Tm.trans A b c d q s)))
      (Tm.trans (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a c d (Tm.trans A a b c p q) s) (Tm.trans A a b d p (Tm.trans A b c d q s))
        (Tm.compL A a c d (Tm.trans A a b c p q) r s t) (Tm.assoc A a b c d p q s))
      (Tm.trans (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a b d p (Tm.trans A b c d q r)) (Tm.trans A a b d p (Tm.trans A b c d q s))
        (Tm.assoc A a b c d p q r)
        (Tm.compL A a b d p (Tm.trans A b c d q r) (Tm.trans A b c d q s)
          (Tm.compL A b c d q r s t))) := by
  obtain ⟨hY, hr, _⟩ := ht.regular.2.id_inv
  have hZ := (Has.trans₂ hq hr).regular.2
  have hX := (hp.trans₂ (Has.trans₂ hq hr)).regular.2
  have ⟨h₂, e⟩ := ap_two (h := Tm.trans A.wk a.wk b.wk d.wk p.wk (Tm.onL A b c d q)) hX
    (hp.onL hZ) (hq.onL hY) ht (Tm.onL_inst _ _ _ _ _ _) (Tm.onL_inst _ _ _ _ _ _)
    (by simp only [Tm.onL, Tm.trans_subst, wk_after, Exp.subst, cons_zero])
  have m := Has.assoc (A := A.wk) (a := a.wk) (b := b.wk) (c := c.wk) (d := d.wk) (hp.more hY)
    (hq.more hY) (more_var hY)
  simp only [Tm.onL_inst] at e
  rw [← Tm.trans_wk] at m
  exact naturality hX ((hp.trans₂ hq).onL hY) h₂ m ht (by simp) (by simp)
    (by simp) (by simp) (by simp [Exp.subst]) (by simp [Exp.subst])
    (.self (Has.compL (hp.trans₂ hq) ht)) e

theorem assoc_natural_mid (hp : Δ.Has p (.id A a b)) (ht : Δ.Has t (.id (.id A b c) q s))
    (hr : Δ.Has r (.id A c d)) :
    Connected R Δ.ctx (.id (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a b d p (Tm.trans A b c d s r)))
      (Tm.trans (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a c d (Tm.trans A a b c p s) r) (Tm.trans A a b d p (Tm.trans A b c d s r))
        (Tm.compR A a c d r (Tm.trans A a b c p q) (Tm.trans A a b c p s)
          (Tm.compL A a b c p q s t)) (Tm.assoc A a b c d p s r))
      (Tm.trans (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a b d p (Tm.trans A b c d q r)) (Tm.trans A a b d p (Tm.trans A b c d s r))
        (Tm.assoc A a b c d p q r)
        (Tm.compL A a b d p (Tm.trans A b c d q r) (Tm.trans A b c d s r)
          (Tm.compR A b c d r q s t))) := by
  obtain ⟨hY, hq, _⟩ := ht.regular.2.id_inv
  have hZ := (Has.trans₂ hq hr).regular.2
  have hZ' := (hp.trans₂ hq).regular.2
  have hX := (hp.trans₂ (Has.trans₂ hq hr)).regular.2
  have ⟨h₁, e₁⟩ := ap_two (h := Tm.trans A.wk a.wk c.wk d.wk (Tm.onL A a b c p) r.wk) hX
    (hr.onR hZ') (hp.onL hY) ht (Tm.onL_inst _ _ _ _ _ _) (Tm.onL_inst _ _ _ _ _ _)
    (by simp only [Tm.onR, Tm.trans_subst, wk_after, Exp.subst, cons_zero])
  have ⟨h₂, e₂⟩ := ap_two (h := Tm.trans A.wk a.wk b.wk d.wk p.wk (Tm.onR A b c d r)) hX
    (hp.onL hZ) (hr.onR hY) ht (Tm.onR_inst _ _ _ _ _ _) (Tm.onR_inst _ _ _ _ _ _)
    (by simp only [Tm.onL, Tm.trans_subst, wk_after, Exp.subst, cons_zero])
  have m := Has.assoc (A := A.wk) (a := a.wk) (b := b.wk) (c := c.wk) (d := d.wk) (hp.more hY)
    (more_var hY) (hr.more hY)
  simp only [Tm.onL_inst, Tm.onR_inst] at e₁ e₂
  exact naturality hX h₁ h₂ m ht (by simp) (by simp)
    (by simp) (by simp) (by simp [Exp.subst]) (by simp [Exp.subst]) e₁ e₂

theorem assoc_natural_left (ht : Δ.Has t (.id (.id A a b) p s)) (hq : Δ.Has q (.id A b c))
    (hr : Δ.Has r (.id A c d)) :
    Connected R Δ.ctx (.id (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a b d s (Tm.trans A b c d q r)))
      (Tm.trans (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a c d (Tm.trans A a b c s q) r) (Tm.trans A a b d s (Tm.trans A b c d q r))
        (Tm.compR A a c d r (Tm.trans A a b c p q) (Tm.trans A a b c s q)
          (Tm.compR A a b c q p s t)) (Tm.assoc A a b c d s q r))
      (Tm.trans (.id A a d) (Tm.trans A a c d (Tm.trans A a b c p q) r)
        (Tm.trans A a b d p (Tm.trans A b c d q r)) (Tm.trans A a b d s (Tm.trans A b c d q r))
        (Tm.assoc A a b c d p q r) (Tm.compR A a b d (Tm.trans A b c d q r) p s t)) := by
  obtain ⟨hY, hp, _⟩ := ht.regular.2.id_inv
  have hZ := (Has.trans₂ hp hq).regular.2
  have hX := (Has.trans₂ hp (hq.trans₂ hr)).regular.2
  have ⟨h₁, e⟩ := ap_two (h := Tm.trans A.wk a.wk c.wk d.wk (Tm.onR A a b c q) r.wk) hX
    (hr.onR hZ) (hq.onR hY) ht (Tm.onR_inst _ _ _ _ _ _) (Tm.onR_inst _ _ _ _ _ _)
    (by simp only [Tm.onR, Tm.trans_subst, wk_after, Exp.subst, cons_zero])
  have m := Has.assoc (A := A.wk) (a := a.wk) (b := b.wk) (c := c.wk) (d := d.wk) (more_var hY)
    (hq.more hY) (hr.more hY)
  simp only [Tm.onR_inst] at e
  rw [← Tm.trans_wk A b c d q r] at m
  exact naturality hX h₁ ((hq.trans₂ hr).onR hY) m ht (by simp) (by simp)
    (by simp) (by simp) (by simp [Exp.subst]) (by simp [Exp.subst]) e
    (.self (Has.compR (hq.trans₂ hr) ht))

end Connected

end ComputationalPaths.DependentPath
