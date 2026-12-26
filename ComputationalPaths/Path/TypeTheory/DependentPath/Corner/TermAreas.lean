/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Interpretation
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotExact
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseLoops

/-!
# The areas of terms

`HasAr D num ρ t e f n`: the value of the term `t` is a square between the loops `e` and `f` with
the area `n`.

* `HasAr.symm`, `HasAr.trans`, `HasAr.map`: inverses, composites, and the action of a term.
* `HasAr.eq_of_same`: connected terms have the same area.
* `HasAr.core`: a term without the steps that can be twisted has the same area for all twists.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G}
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]

section
variable (D : Dat G H A) (num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A)

/-- The term has a square between `e` and `f` with the area `n` as its value. -/
def HasAr (ρ : Env.{v + 1} St.one) (t : Exp S .tm) (e f : Sec (LT H A St.one).fm.toPre)
    (n : A) : Prop :=
  ∃ x : Sec ((LT H A St.one).path e f).fm.toPre, EvM (D.J num S) ρ t ⟨_, x⟩ ∧ (sq x).ar = n

variable {D num} {ρ : Env.{v + 1} St.one}

theorem ev_LT {ρ : Env.{v + 1} K} (a b : G.Vertex) : EvT (D.J num S) ρ
    (Coef.pathTy S a b) (LT H A K) :=
  .id .base .vertex .vertex

theorem HasAr.unique {t : Exp S .tm} {e f e' f' : Sec (LT H A St.one).fm.toPre} {n m : A}
    (h : HasAr D num ρ t e f n) (h' : HasAr D num ρ t e' f' m) : n = m := by
  obtain ⟨x, hx, rfl⟩ := h; obtain ⟨y, hy, rfl⟩ := h'
  exact congrArg Bs.ar (sq_congr (Ev.uniq (k := .tm) hx hy))

theorem line_kon (e : Sec (LT H A K).fm.toPre) : line (X := (LT H A K).fm) (kon e) = e.sub pr :=
  line_const (X := (LT H A K).fm) e

theorem HasAr.symm_ty {T : Exp S .ty} {s t p : Exp S .tm} {e f : Sec (LT H A St.one).fm.toPre} {n :
    A}
    (hT : ∀ {K : St} {ρ : Env.{v + 1} K}, EvT (D.J num S) ρ T (LT H A K))
    (hs : EvM (D.J num S) ρ s ⟨LT H A St.one, e⟩) (h : HasAr D num ρ p e f n) :
    HasAr D num ρ (Tm.symm T s t p) f e (-n) := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨q, hq⟩ := ev_symm (b := t) hT hs hx
  refine ⟨q, hq, ?_⟩
  have e₀ : (Zt x (kon e)).sub (side false id) = (LT H A St.one).path e e :=
    congrArg (fun s => (LT H A St.one).path s ((line (X := (LT H A St.one).fm) (kon e)).sub
      (side false id))) (line_left (X := (LT H A St.one).fm) x) |>.trans
        (congrArg ((LT H A St.one).path e) (line_left (X := (LT H A St.one).fm) (kon e)))
  obtain ⟨y, hy⟩ := Dv.of_ty (x := ⟨_, kon e⟩) e₀.symm
  have k : EvM (D.J num S) ρ (Tm.symm T s t p) (str (Zt x (kon e)) y) := by
    refine .J hx (.id (Ev.wk₂ (k := .ty) hT) .var ?_) (EvM.cast (.refl hs) hy)
    exact EvM.cast (Ev.wk₂ (k := .tm) hs) (congrArg (Dv.mk _) (line_kon e).symm)
  have := ar_str hy.symm (Ev.uniq (k := .tm) k hq)
  rw [this, ar_kon]; abel

theorem HasAr.trans_ty {T : Exp S .ty} {s t w p q : Exp S .tm}
    {e f g : Sec (LT H A St.one).fm.toPre} {n m : A}
    (hT : ∀ {K : St} {ρ : Env.{v + 1} K}, EvT (D.J num S) ρ T (LT H A K)) (hs :
        EvM (D.J num S) ρ s ⟨LT H A St.one, e⟩) (h : HasAr D num ρ p e f n)
    (h' : HasAr D num ρ q f g m) :
    HasAr D num ρ (Tm.trans T s t w p q) e g (n + m) := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  obtain ⟨r, hr⟩ := ev_trans (b := t) (t := w) hT hs hx hy
  refine ⟨r, hr, ?_⟩
  have e₀ : (Zt (kon e) y).sub (side false id) = (LT H A St.one).path e f :=
    congrArg (fun s => (LT H A St.one).path s ((line (X := (LT H A St.one).fm) y).sub
      (side false id))) (line_left (X := (LT H A St.one).fm) (kon e)) |>.trans
        (congrArg ((LT H A St.one).path e) (line_left (X := (LT H A St.one).fm) y))
  obtain ⟨z, hz⟩ := Dv.of_ty (x := ⟨_, x⟩) e₀.symm
  have k : EvM (D.J num S) ρ (Tm.trans T s t w p q) (str (Zt (kon e) y) z) := by
    refine .J hy (.id (Ev.wk₂ (k := .ty) hT) ?_ .var) (EvM.cast hx hz)
    exact EvM.cast (Ev.wk₂ (k := .tm) hs) (congrArg (Dv.mk _) (line_kon e).symm)
  have := ar_str hz.symm (Ev.uniq (k := .tm) k hr)
  rw [this, ar_kon]; abel

theorem HasAr.symm {a b : G.Vertex} {s t p : Exp S .tm} {e f : Sec (LT H A St.one).fm.toPre} {n : A}
    (hs : EvM (D.J num S) ρ s ⟨LT H A St.one, e⟩) (h : HasAr D num ρ p e f n) :
    HasAr D num ρ (Tm.symm (Coef.pathTy S a b) s t p) f e (-n) := .symm_ty (ev_LT a b) hs h

theorem HasAr.trans {a b : G.Vertex} {s t w p q : Exp S .tm} {e f g : Sec (LT H A St.one).fm.toPre}
    {n m : A} (hs : EvM (D.J num S) ρ s ⟨LT H A St.one, e⟩) (h : HasAr D num ρ p e f n)
    (h' : HasAr D num ρ q f g m) :
    HasAr D num ρ (Tm.trans (Coef.pathTy S a b) s t w p q) e g (n + m) :=
  .trans_ty (ev_LT a b) hs h h'

/-- The area of a loop that depends on a path. -/
theorem HasAr.map {a b : G.Vertex} {u s t p : Exp S .tm} {W : T.{v + 1} St.one}
    {c d : Sec W.fm.toPre}
    {p' : Sec (W.path c d).fm.toPre} (hs : EvM (D.J num S) ρ s ⟨W, c⟩)
    (hp : EvM (D.J num S) ρ p ⟨_, p'⟩) {l : Sec (LT H A I₁).fm.toPre}
    (hu : EvM (D.J num S) (extP ρ p') u ⟨LT H A I₁, l⟩) {e f : Sec (LT H A St.one).fm.toPre}
    (h₀ : l.sub (side false id) = e) (h₁ : l.sub (side true id) = f) :
    HasAr D num ρ (Tm.map (Coef.pathTy S a b) u s t p) e f (lp l).ar := by
  let r : Sec ((LT H A St.one).path e f).fm.toPre := ofLine (X := (LT H A St.one).fm) l h₀ h₁
  have hr : line (X := (LT H A St.one).fm) r = l := line_ofLine (X := (LT H A St.one).fm) l h₀ h₁
  have k := ev_map (b := t) (ev_LT a b) hs hp r (EvM.cast hu (congrArg (Dv.mk _) hr.symm))
  obtain ⟨q, hq⟩ := str_path r
  refine ⟨q, EvM.cast k hq, ?_⟩
  have e₀ : (LT H A St.one).sub pr = LT H A I₁ := rfl
  have hZ : ((LT H A St.one).sub pr).path (e.sub pr) (line (X := (LT H A St.one).fm) r) =
      Zt (kon e) r := congrArg (fun s => ((LT H A St.one).sub pr).path s _) (line_kon e).symm
  obtain ⟨y, hy⟩ := Dv.of_ty (x := ⟨_, kon e⟩) (X := (Zt (kon e) r).sub (side false id)) (by
    refine Eq.trans ?_ (congrArg (fun Z : T I₁ => Z.sub (side false id)) hZ)
    exact (congrArg ((LT H A St.one).path e) (line_left (X := (LT H A St.one).fm) r)).symm)
  have h := str_congr hZ ((conn_left r).trans hy)
  have := ar_str hy.symm (h.symm.trans hq)
  rw [this, ar_kon, sq_eq, hr]; abel

/-- Connected closed paths have the same area. -/
theorem HasAr.eq_of_same {R : Relations G} (hI : (D.J num S).Good S R) (hT : ¬ S.TriangleAll)
    (hS : ¬ S.Sets) {a b : G.Vertex} {p q s t : Exp S .tm}
    (h : Same₂ R (.vertex a) (.vertex b) p q s t) {e f e' f' : Sec (LT H A St.one).fm.toPre}
    {n m : A}
    (hs : HasAr D num ρ s e f n) (ht : HasAr D num ρ t e' f' m) : n = m := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨X, x, hX, hx⟩ := sound hI hT hS hr ρ (fun i A l => nomatch l)
  obtain ⟨x₁, h₁, rfl⟩ := hs; obtain ⟨x₂, h₂, rfl⟩ := ht
  have hE := hr.regular.2.id_inv.1
  obtain ⟨Y, hY⟩ := sound hI hT hS hE ρ (fun i A l => nomatch l)
  obtain ⟨y₁, k₁⟩ := (sound hI hT hS hr.regular.2.id_inv.2.1 ρ (fun i A l => nomatch l)).at hY
  obtain ⟨y₂, k₂⟩ := (sound hI hT hS hr.regular.2.id_inv.2.2 ρ (fun i A l => nomatch l)).at hY
  cases Ev.uniq (k := .ty) hX (.id hY k₁ k₂)
  cases Ev.uniq (k := .tm) h₁ k₁
  obtain ⟨-, i₁, i₂⟩ := T.path_inj (congrArg Dv.ty (Ev.uniq (k := .tm) h₂ k₂))
  cases i₁; cases i₂
  cases Ev.uniq (k := .tm) h₂ k₂
  exact ar_eq x

/-- A term without the steps that can be twisted has the same area in both interpretations. -/
theorem HasAr.core {D' : Dat G H A} (hD : @D'.ho = @D.ho) {t : Exp S .tm} (ht : t.Core True)
    {e f : Sec (LT H A St.one).fm.toPre} {n : A} (h : HasAr D num ρ t e f n) :
    HasAr D' num ρ t e f n := by
  obtain ⟨x, hx, k⟩ := h
  refine ⟨x, ?_, k⟩
  rcases D with ⟨ho, a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅⟩
  rcases D' with ⟨ho', b₁, b₂, b₃, b₄, b₅, k₁, k₂, k₃, k₄, k₅⟩
  cases hD
  exact Ev.changed (k := .tm) (I := Dat.J ⟨ho, a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅⟩ num S)
    (c₀ := True) (fun _ _ _ _ _ => rfl) hx ht
end

end ComputationalPaths.DependentPath.Corner
