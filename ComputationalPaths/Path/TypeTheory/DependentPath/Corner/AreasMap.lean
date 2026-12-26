/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Areas

/-!
# The area of a composite that depends on a parameter

`ar_comp`: two composites of loops over a line, with the same loops at the ends of the line, have
areas that differ by the differences of the parts.  The part after the first loop is moved by the
holonomy of that loop.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
variable {K L M N : St}
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]

/-- The stage with one coordinate. -/
abbrev I₁ : St := St.dbl St.one

/-- A loop as a section over the line. -/
noncomputable abbrev ln (p : Sec (LT H A K).fm.toPre) : Sec ((BT H A K).sub pr).fm.toPre :=
  line (X := (BT H A K).fm) (a := oo H A K) (b := oo H A K) p

/-- The line of types of a composite of loops. -/
noncomputable abbrev Yt (α β : Sec (LT H A K).fm.toPre) : T.{v + 1} (St.dbl K) :=
  ((BT H A K).sub pr).path (ln α) (ln β)

/-- The holonomy at the start. -/
def Bs.hol (b : Bs H A (St.dbl I₁)) : H := b.g (q₂ false false) (q₂ false true)

theorem lp_congr {e f : Sec (BT H A K).fm.toPre} {p : Sec ((BT H A K).path e f).fm.toPre}
    {q : Sec (LT H A K).fm.toPre} (h : Dv.mk _ p = ⟨_, q⟩) : dn (p.val id).1 = lp q :=
  congrArg dn (eq_of_heq (path_res_heq (congrArg Dv.ty h) (Dv.val_heq h)))

/-- The square of a composite. -/
noncomputable def cb (α β : Sec (LT H A K).fm.toPre)
    (y : Sec ((Yt α β).sub (side false id)).fm.toPre) :
    Bs H A (St.dbl (St.dbl K)) := dn (((Yt α β).fm.fl y).val id).1

section
variable {α β δ ρ : Sec (LT H A K).fm.toPre} {y : Sec ((Yt α β).sub (side false id)).fm.toPre}

theorem cb_left : (cb α β y).res (side false id) = lp α :=
  congrArg dn ((((Yt α β).fm.fl y).val id).2.1.trans (line_val (X := (BT H A K).fm) α))

theorem cb_right : (cb α β y).res (side true id) = lp β :=
  congrArg dn ((((Yt α β).fm.fl y).val id).2.2.trans (line_val (X := (BT H A K).fm) β))

theorem cb_start (hy : Dv.mk _ y = ⟨LT H A K, δ⟩) : (cb α β y).res (up (side false id)) = lp δ := by
  refine (congrArg (fun q => dn (Subtype.val q))
      (((Yt α β).fm.fl y).res (side false id) id)).trans ?_
  refine Eq.trans ?_ (lp_congr (e := (line (X := (BT H A K).fm) α).sub (side false id))
    (f := (line (X := (BT H A K).fm) β).sub (side false id)) hy)
  exact congrArg (fun s : Sec ((Yt α β).sub (side false id)).fm.toPre =>
      dn (Subtype.val (s.val id)))
    (Fm.fl_left (Yt α β).fm y)

theorem cb_end (hz : str (Yt α β) y = ⟨LT H A K, ρ⟩) :
    (cb α β y).res (up (side true id)) = lp ρ := by
  refine (congrArg (fun q => dn (Subtype.val q))
      (((Yt α β).fm.fl y).res (side true id) id)).trans ?_
  refine Eq.trans ?_ (lp_congr (e := (line (X := (BT H A K).fm) α).sub (side true id))
    (f := (line (X := (BT H A K).fm) β).sub (side true id)) hz)
  exact congrArg (fun s : Sec ((Yt α β).sub (side true id)).fm.toPre => dn (Subtype.val (s.val id)))
    (Fm.fl_right (Yt α β).fm y)

theorem cb_sub {α' β' δ' : Sec (LT H A K).fm.toPre}
    {y' : Sec ((Yt α' β').sub (side false id)).fm.toPre}
    (hy : Dv.mk _ y = ⟨LT H A K, δ⟩) (hy' : Dv.mk _ y' = ⟨LT H A K, δ'⟩) (f : L → K)
    (hα : α.sub f = α'.sub f) (hβ : β.sub f = β'.sub f) (hδ : δ.sub f = δ'.sub f) :
    (cb α β y).res (up (up f)) = (cb α' β' y').res (up (up f)) := by
  have h : (Yt α β).sub (up f) = (Yt α' β').sub (up f) :=
    congrArg₂ (fun a b : Sec (LT H A L).fm.toPre => Yt a b) hα hβ
  have k : Dv.sub ⟨_, y⟩ f = Dv.sub ⟨_, y'⟩ f := by
    rw [hy, hy']; exact congrArg (Dv.mk (LT H A L)) hδ
  have e := Fm.fl_congr h (d := y.sub f) (d' := y'.sub f) k
  have r : ∀ {α β : Sec (LT H A K).fm.toPre} (y : Sec ((Yt α β).sub (side false id)).fm.toPre),
      (cb α β y).res (up (up f)) = dn ((((Yt α β).fm.fl y).sub (up f)).val id).1 := fun y =>
    congrArg (fun q => dn (Subtype.val q)) (((Yt _ _).fm.fl y).res (up f) id)
  rw [r, r]
  exact congrArg dn (eq_of_heq (path_res_heq (A := (BT H A L).sub pr) (B := (BT H A L).sub pr)
    (a := ln (K := L) (α.sub f)) (b := ln (K := L) (β.sub f))
    (a' := ln (K := L) (α'.sub f)) (b' := ln (K := L) (β'.sub f))
    (congrArg Dv.ty e) (Dv.val_heq e)))
end

/-- **The areas of two composites that agree at both ends of the parameter.** -/
theorem ar_comp {α β δ ρ α' β' δ' ρ' : Sec (LT H A I₁).fm.toPre}
    {y : Sec ((Yt α β).sub (side false id)).fm.toPre}
    {y' : Sec ((Yt α' β').sub (side false id)).fm.toPre}
    (hy : Dv.mk _ y = ⟨LT H A I₁, δ⟩) (hy' : Dv.mk _ y' = ⟨LT H A I₁, δ'⟩)
    (hz : str (Yt α β) y = ⟨LT H A I₁, ρ⟩) (hz' : str (Yt α' β') y' = ⟨LT H A I₁, ρ'⟩)
    (hα : ∀ e, α.sub (side e id) = α'.sub (side e id))
    (hβ : ∀ e, β.sub (side e id) = β'.sub (side e id))
    (hδ : ∀ e, δ.sub (side e id) = δ'.sub (side e id)) :
    (lp α).hol • ((lp ρ).ar - (lp ρ').ar) = (lp δ).ar - (lp δ').ar +
      (lp δ).hol • ((lp β).ar - (lp β').ar) - ((lp α).ar - (lp α').ar) := by
  have key : ∀ {α β δ ρ : Sec (LT H A I₁).fm.toPre}
      {y : Sec ((Yt α β).sub (side false id)).fm.toPre}
      (hy : Dv.mk _ y = ⟨LT H A I₁, δ⟩) (hz : str (Yt α β) y = ⟨LT H A I₁, ρ⟩),
      (lp α).hol • (lp ρ).ar = (lp δ).ar + (lp δ).hol • (lp β).ar - (lp α).ar +
        (((cb α β y).res (up (up (side true id)))).ar -
          ((cb α β y).res (up (up (side false id)))).ar) := by
    intro α β δ ρ y hy hz
    have S := (cb α β y).stokes q₃
    have g₁ : (cb α β y).g (q₃ false false false) (q₃ true false false) = 1 := by
      have h : (lp α).g (q₂ false false) (q₂ true false) = 1 := pt_g (lp_side α false) _ _
      rw [← h, ← cb_left (β := β) (y := y)]; rfl
    have g₂ : (cb α β y).g (q₃ false false false) (q₃ false true false) = (lp α).hol := by
      rw [← cb_left (β := β) (y := y)]; rfl
    have g₃ : (cb α β y).g (q₃ false false false) (q₃ false false true) = (lp δ).hol := by
      rw [← cb_start hy]; rfl
    rw [g₁, g₂, g₃, one_smul] at S
    have a₀ : (cb α β y).prism (q₃ false false false) (q₃ false false true) (q₃ true false false)
      (q₃ true false true) = (lp δ).ar := by rw [← cb_start hy]; rfl
    have a₁ : (cb α β y).prism (q₃ false true false) (q₃ false true true) (q₃ true true false)
      (q₃ true true true) = (lp ρ).ar := by rw [← cb_end hz]; rfl
    have a₂ : (cb α β y).prism (q₃ false false false) (q₃ false true false) (q₃ true false false)
      (q₃ true true false) = (lp α).ar := by rw [← cb_left (β := β) (y := y)]; rfl
    have a₃ : (cb α β y).prism (q₃ false false true) (q₃ false true true) (q₃ true false true)
      (q₃ true true true) = (lp β).ar := by rw [← cb_right (α := α) (y := y)]; rfl
    rw [a₀, a₁, a₂, a₃] at S
    rw [← sub_eq_zero, ← neg_eq_zero, ← S]
    simp only [Bs.ar, Bs.prism]
    abel
  have h := key hy hz
  have h' := key hy' hz'
  have E : ∀ {a b : Sec (LT H A I₁).fm.toPre}, (∀ e, a.sub (side e id) = b.sub (side e id)) →
      (lp a).hol = (lp b).hol := fun {a b} h => by
    have k : (lp a).res (up (side false id)) = (lp b).res (up (side false id)) := by
      rw [← lp_sub, ← lp_sub]; exact congrArg (lp (K := St.one)) (h false)
    exact congrArg (fun b => b.g (cn BsComp.oo false) (cn BsComp.oo true)) k
  rw [← E hα, ← E hδ] at h'
  rw [← cb_sub hy hy' _ (hα true) (hβ true) (hδ true), ← cb_sub hy hy' _ (hα false) (hβ false)
      (hδ false)] at h'
  rw [smul_sub, h, h', smul_sub]; abel

end ComputationalPaths.DependentPath.Corner
