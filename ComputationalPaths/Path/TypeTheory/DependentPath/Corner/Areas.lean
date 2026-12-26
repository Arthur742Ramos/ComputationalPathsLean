/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Stokes

/-!
# The area of a square of loops

`LT H A K` is the type of loops at the point of the base.  A path between two loops is a square
(`sq`) with a number, its area (`Bs.ar`).

* `ar_eq`: paths between loops that are connected have the same area.
* `ar_kon`: the constant path has area zero.
* `ar_str`: the area of a composite is the sum of the areas, with signs.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
variable {K L M N : St}

variable (H A : Type v) [Group H] [AddCommGroup A] [DistribMulAction H A]

/-- The base over a stage. -/
noncomputable def BT (K : St) : T.{v + 1} K := T.atom ((Bsf H A).ulift.sub fun _ : K => ())

/-- The point of the base. -/
noncomputable def oo (K : St) : Sec (BT H A K).fm.toPre := ⟨fun _ => ⟨Bs.pt⟩, fun _ _ => rfl⟩

/-- The loops of the base. -/
noncomputable def LT (K : St) : T.{v + 1} K := (BT H A K).path (oo H A K) (oo H A K)

variable {H A}

/-- A point of the base over a stage. -/
@[reducible] def dn {x : L → K} (a : (BT H A K).el x) : Bs H A L := ULift.down a

/-- The corners of a square. -/
@[reducible] def q₂ (i j : Bool) : St.dbl (St.dbl St.one) := cn (cn BsComp.oo i) j

/-- The corners of a cube. -/
@[reducible] def q₃ (i j k : Bool) : St.dbl (St.dbl (St.dbl St.one)) := cn (cn (cn BsComp.oo i) j) k

/-- The area of a square. -/
def Bs.ar (b : Bs H A (St.dbl (St.dbl St.one))) : A :=
  b.prism (q₂ false false) (q₂ false true) (q₂ true false) (q₂ true true)

/-- The path of a loop. -/
def lp (p : Sec (LT H A K).fm.toPre) : Bs H A (St.dbl K) := dn (p.val id).1

/-- The square of a path between loops. -/
def sq {e f : Sec (LT H A K).fm.toPre} (p : Sec ((LT H A K).path e f).fm.toPre) :
    Bs H A (St.dbl (St.dbl K)) := dn (p.val id).1.1

theorem lp_side (p : Sec (LT H A K).fm.toPre) (e : Bool) : (lp p).res (side e id) = Bs.pt := by
  cases e
  · exact congrArg dn (p.val id).2.1
  · exact congrArg dn (p.val id).2.2

theorem lp_sub (p : Sec (LT H A K).fm.toPre) (f : L → K) :
    lp (K := L) (p.sub f) = (lp p).res (up f) :=
  congrArg (fun q => dn (Subtype.val q)) (p.res f id).symm

theorem sq_eq {e f : Sec (LT H A K).fm.toPre} (p : Sec ((LT H A K).path e f).fm.toPre) :
    sq p = lp (K := St.dbl K) (line (X := (LT H A K).fm) p) :=
  congrArg (fun q => dn (Subtype.val q)) (line_val (X := (LT H A K).fm) p).symm

theorem sq_left {e f : Sec (LT H A K).fm.toPre} (p : Sec ((LT H A K).path e f).fm.toPre) :
    (sq p).res (up (side false id)) = lp e :=
  (congrArg (Bs.res _) (sq_eq p)).trans ((lp_sub (L := K)
      (line (X := (LT H A K).fm) p) _).symm.trans
    (congrArg lp (line_left (X := (LT H A K).fm) p)))

theorem sq_right {e f : Sec (LT H A K).fm.toPre} (p : Sec ((LT H A K).path e f).fm.toPre) :
    (sq p).res (up (side true id)) = lp f :=
  (congrArg (Bs.res _) (sq_eq p)).trans ((lp_sub (L := K)
      (line (X := (LT H A K).fm) p) _).symm.trans
    (congrArg lp (line_right (X := (LT H A K).fm) p)))

theorem sq_side {e f : Sec (LT H A K).fm.toPre} (p : Sec ((LT H A K).path e f).fm.toPre)
    (i : Bool) :
    (sq p).res (side i id) = Bs.pt := by rw [sq_eq]; exact lp_side _ i

/-! ## Areas of thin squares -/

theorem Bs.ar_pt : (Bs.pt : Bs H A _).ar = 0 := sub_self _

theorem Bs.c_left {K : Type} (b : Bs H A K) (x y : K) : b.c x x y = b.c x x x := by
  have := b.cc x x x y
  rw [b.g_self, one_smul] at this
  have h : b.c x x y - b.c x x x = 0 := by rw [← this]; abel
  exact sub_eq_zero.1 h

theorem Bs.c_right {K : Type} (b : Bs H A K) (x y : K) : b.c x y y = b.g x y • b.c y y y := by
  have := b.cc x y y y
  have h : b.g x y • b.c y y y - b.c x y y = 0 := by rw [← this]; abel
  exact (sub_eq_zero.1 h).symm

theorem pt_c {b : Bs H A (St.dbl K)} {e : Bool} (h : b.res (side e id) = Bs.pt) (x y z : K) :
    b.c (cn x e) (cn y e) (cn z e) = 0 := congrArg (fun b => b.c x y z) h
theorem pt_g {b : Bs H A (St.dbl K)} {e : Bool} (h : b.res (side e id) = Bs.pt) (x y : K) :
    b.g (cn x e) (cn y e) = 1 := congrArg (fun b => b.g x y) h

/-- The square that is constant in the first direction. -/
theorem lp_thin (p : Sec (LT H A St.one).fm.toPre) : ((lp p).res (up pr)).ar = 0 := by
  have h₀ := pt_c (lp_side p false) (() : Unit) () ()
  have h₁ := pt_c (lp_side p true) (() : Unit) () ()
  change (lp p).c _ _ _ - (lp p).c _ _ _ = 0
  refine (congrArg₂ (· - ·) ((lp p).c_left _ _) ((lp p).c_right _ _)).trans ?_
  refine (congrArg₂ (· - ·) h₀ ((congrArg _ h₁).trans (smul_zero _))).trans (sub_zero _)

theorem sq_kon (p : Sec (LT H A K).fm.toPre) : sq (kon p) = (lp p).res (up pr) := by
  rw [sq_eq, kon, line_const]; exact lp_sub p pr

theorem ar_kon (p : Sec (LT H A St.one).fm.toPre) : (sq (kon p)).ar = 0 := by
  rw [sq_kon]; exact lp_thin p

/-! ## Connected paths have the same area -/

theorem cube_g {b : Bs H A (St.dbl (St.dbl (St.dbl St.one)))} (h : b.res (side false id) = Bs.pt)
    (i j k l) : b.g (q₃ i j false) (q₃ k l false) = 1 := pt_g h _ _

theorem ar_eq {e f : Sec (LT H A St.one).fm.toPre} {p q : Sec ((LT H A St.one).path e f).fm.toPre}
    (h : Sec (((LT H A St.one).path e f).path p q).fm.toPre) : (sq p).ar = (sq q).ar := by
  let l := line (X := ((LT H A St.one).path e f).fm) h
  let b : Bs H A (St.dbl (St.dbl (St.dbl St.one))) := dn (l.val id).1.1
  have hs : ∀ i, b.res (side i id) = Bs.pt := fun i => by
    cases i
    · exact congrArg dn (l.val id).1.2.1
    · exact congrArg dn (l.val id).1.2.2
  have h₀ : b.res (up (up (side false id))) = sq p := by
    refine (congrArg (fun q => dn (Subtype.val (Subtype.val q)))
        (l.res (side false id) id)).trans ?_
    exact congrArg (sq (K := St.one)) (line_left (X := ((LT H A St.one).path e f).fm) h)
  have h₁ : b.res (up (up (side true id))) = sq q := by
    refine (congrArg (fun q => dn (Subtype.val (Subtype.val q))) (l.res (side true id) id)).trans ?_
    exact congrArg (sq (K := St.one)) (line_right (X := ((LT H A St.one).path e f).fm) h)
  have e₀ : b.res (up (side false id)) = (lp e).res (up pr) :=
    (congrArg (fun q => dn (Subtype.val q)) (l.val id).2.1).trans (lp_sub e pr)
  have e₁ : b.res (up (side true id)) = (lp f).res (up pr) :=
    (congrArg (fun q => dn (Subtype.val q)) (l.val id).2.2).trans (lp_sub f pr)
  have S := b.stokes q₃
  rw [cube_g (hs false), cube_g (hs false), one_smul, one_smul] at S
  have a₀ : b.prism (q₃ false false false) (q₃ false false true) (q₃ false true false)
    (q₃ false true true) = (sq p).ar := by rw [← h₀]; rfl
  have a₁ : b.prism (q₃ true false false) (q₃ true false true) (q₃ true true false)
    (q₃ true true true) = (sq q).ar := by rw [← h₁]; rfl
  have a₂ : b.prism (q₃ false false false) (q₃ false false true) (q₃ true false false)
    (q₃ true false true) = 0 := by rw [← lp_thin e, ← e₀]; rfl
  have a₃ : b.prism (q₃ false true false) (q₃ false true true) (q₃ true true false)
    (q₃ true true true) = 0 := by rw [← lp_thin f, ← e₁]; rfl
  have a₄ : ∀ i, b.prism (q₃ false false i) (q₃ false true i) (q₃ true false i)
      (q₃ true true i) = 0 := fun i => by
    exact (congrArg₂ (· - ·) (pt_c (hs i) _ _ _) (pt_c (hs i) _ _ _)).trans (sub_zero _)
  rw [a₀, a₁, a₂, a₃, a₄, a₄, smul_zero] at S
  simp only [sub_zero, add_zero] at S
  exact (sub_eq_zero.1 S).symm

/-! ## Composites -/

/-- The line of types of a composite. -/
noncomputable abbrev Zt {e₀ e₁ f₀ f₁ : Sec (LT H A K).fm.toPre}
    (α : Sec ((LT H A K).path e₀ e₁).fm.toPre) (β : Sec ((LT H A K).path f₀ f₁).fm.toPre) :
    T.{v + 1} (St.dbl K) :=
  ((LT H A K).sub pr).path (line (X := (LT H A K).fm) α) (line (X := (LT H A K).fm) β)

theorem sq_congr {e f e' f' : Sec (LT H A K).fm.toPre} {p : Sec ((LT H A K).path e f).fm.toPre}
    {q : Sec ((LT H A K).path e' f').fm.toPre} (h : Dv.mk _ p = ⟨_, q⟩) : sq p = sq q := by
  obtain ⟨-, h₁, h₂⟩ := T.path_inj (congrArg Dv.ty h)
  cases h₁; cases h₂; cases Dv.inj h; rfl

/-- **The area of a composite of squares.** -/
theorem ar_str {e₀ e₁ f₀ f₁ : Sec (LT H A St.one).fm.toPre}
    {α : Sec ((LT H A St.one).path e₀ e₁).fm.toPre} {β : Sec ((LT H A St.one).path f₀ f₁).fm.toPre}
    {x : Sec ((LT H A St.one).path e₀ f₀).fm.toPre}
    {y : Sec ((Zt α β).sub (side false id)).fm.toPre}
    (hy : Dv.mk _ y = ⟨_, x⟩) {z : Sec ((LT H A St.one).path e₁ f₁).fm.toPre}
    (hz : str (Zt α β) y = ⟨_, z⟩) : (sq z).ar = (sq x).ar + (sq β).ar - (sq α).ar := by
  let l := (Zt α β).fm.fl y
  let b : Bs H A (St.dbl (St.dbl (St.dbl St.one))) := dn (l.val id).1.1
  have hs : ∀ i, b.res (side i id) = Bs.pt := fun i => by
    cases i
    · exact congrArg dn (l.val id).1.2.1
    · exact congrArg dn (l.val id).1.2.2
  have h₀ : b.res (up (up (side false id))) = sq x := by
    refine (congrArg (fun q => dn (Subtype.val (Subtype.val q)))
        (l.res (side false id) id)).trans ?_
    refine Eq.trans ?_ (sq_congr (e := (line (X := (LT H A St.one).fm) α).sub (side false id))
      (f := (line (X := (LT H A St.one).fm) β).sub (side false id)) hy)
    exact congrArg (fun s : Sec ((Zt α β).sub (side false id)).fm.toPre =>
      dn (Subtype.val (Subtype.val (s.val id)))) (Fm.fl_left (Zt α β).fm y)
  have h₁ : b.res (up (up (side true id))) = sq z := by
    refine (congrArg (fun q => dn (Subtype.val (Subtype.val q))) (l.res (side true id) id)).trans ?_
    refine Eq.trans ?_ (sq_congr (e := (line (X := (LT H A St.one).fm) α).sub (side true id))
      (f := (line (X := (LT H A St.one).fm) β).sub (side true id)) hz)
    exact congrArg (fun s : Sec ((Zt α β).sub (side true id)).fm.toPre =>
      dn (Subtype.val (Subtype.val (s.val id)))) (Fm.fl_right (Zt α β).fm y)
  have e₀ : b.res (up (side false id)) = sq α :=
    (congrArg (fun q => dn (Subtype.val q)) (l.val id).2.1).trans (sq_eq α).symm
  have e₁ : b.res (up (side true id)) = sq β :=
    (congrArg (fun q => dn (Subtype.val q)) (l.val id).2.2).trans (sq_eq β).symm
  have S := b.stokes q₃
  rw [cube_g (hs false), cube_g (hs false), one_smul, one_smul] at S
  have a₀ : b.prism (q₃ false false false) (q₃ false false true) (q₃ false true false)
    (q₃ false true true) = (sq x).ar := by rw [← h₀]; rfl
  have a₁ : b.prism (q₃ true false false) (q₃ true false true) (q₃ true true false)
    (q₃ true true true) = (sq z).ar := by rw [← h₁]; rfl
  have a₂ : b.prism (q₃ false false false) (q₃ false false true) (q₃ true false false)
    (q₃ true false true) = (sq α).ar := by rw [← e₀]; rfl
  have a₃ : b.prism (q₃ false true false) (q₃ false true true) (q₃ true true false)
    (q₃ true true true) = (sq β).ar := by rw [← e₁]; rfl
  have a₄ : ∀ i, b.prism (q₃ false false i) (q₃ false true i) (q₃ true false i)
      (q₃ true true i) = 0 := fun i => by
    exact (congrArg₂ (· - ·) (pt_c (hs i) _ _ _) (pt_c (hs i) _ _ _)).trans (sub_zero _)
  rw [a₀, a₁, a₂, a₃, a₄, a₄, smul_zero] at S
  simp only [sub_zero, add_zero] at S
  rw [← sub_eq_zero, ← S]; abel

end ComputationalPaths.DependentPath.Corner
