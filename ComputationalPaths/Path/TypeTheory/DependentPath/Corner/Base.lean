/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Forms
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The base: a space with a given first and second homotopy

For a group `H` that acts on an abelian group `A`, a point of the base over a stage is a function
`g` on the edges with values in `H` and a function `c` on the triangles with values in `A`, with
the equations of a cocycle (`Bs`).

* `BsComp.out`: composition.  The missing side is computed from the open box.
* `Bsf H A`: the base as a type over a stage.
* `Bs.tw`: a path is changed by an invariant element of `A`.  Its ends stay as they are
  (`Bs.tw_left`, `Bs.tw_right`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

variable (H A : Type v) [Group H] [AddCommGroup A] [DistribMulAction H A]

/-- The points over a stage: holonomies along the edges and numbers on the triangles. -/
@[ext] structure Bs (K : Type) where
  g : K → K → H
  c : K → K → K → A
  gg : ∀ x y z, g x y * g y z = g x z
  cc : ∀ x y z w, g x y • c y z w - c x z w + c x y w - c x y z = 0

variable {H A}

theorem Bs.g_self {K : Type} (b : Bs H A K) (x : K) : b.g x x = 1 := by
  have := b.gg x x x; exact mul_eq_left.1 this

/-- Restriction. -/
@[reducible] def Bs.res {K L : Type} (f : L → K) (b : Bs H A K) : Bs H A L :=
  ⟨fun x y => b.g (f x) (f y), fun x y z => b.c (f x) (f y) (f z), fun _ _ _ => b.gg _ _ _,
    fun _ _ _ _ => b.cc _ _ _ _⟩

/-- The point of the base. -/
@[reducible] def Bs.pt {K : Type} : Bs H A K :=
  ⟨fun _ _ => 1, fun _ _ _ => 0, fun _ _ _ => one_mul _, fun _ _ _ _ => by simp⟩

/-- The number on a prism. -/
def Bs.prism {K : Type} (b : Bs H A K) (x x' y y' : K) : A := b.c x y y' - b.c x x' y'

theorem Bs.prism_eq {K : Type} (b : Bs H A K) (x x' y y' z z' : K) :
    b.g x x' • b.c x' y' z' = b.c x y z -
      (b.g x y • b.prism y y' z z' - b.prism x x' z z' + b.prism x x' y y') := by
  have h₁ := b.cc x y z z'
  have h₂ := b.cc x y y' z'
  have h₃ := b.cc x x' y' z'
  simp only [Bs.prism, smul_sub]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· - ·) h₃ h₂) h₁).trans (by simp))
  abel

namespace BsComp

/-- A corner of the next stage. -/
@[reducible] def cn (x : K) (e : Bool) : St.dbl K := Prod.mk (α := K) x e

/-- The corner of the first stage. -/
@[reducible] def oo : St.one := ()

/-- A point and a pair of points as maps. -/
def one (x : K) : St.one → K := fun _ => x

/-- A pair of points as a map. -/
def two (x y : K) : St.dbl St.one → K := fun t => if t.2 then y else x

theorem comp_one (f : L → K) (x : L) : f ∘ one x = one (f x) := rfl
theorem comp_two (f : L → K) (x y : L) : f ∘ two x y = two (f x) (f y) := by
  funext t; simp only [two, Function.comp]; split <;> rfl

theorem two_fst {χ : Sieve K} {x y : K} (h : χ.mem (two x y)) : χ.mem (one x) :=
  χ.comp (fun _ => cn oo false) h
theorem two_snd {χ : Sieve K} {x y : K} (h : χ.mem (two x y)) : χ.mem (one y) :=
  χ.comp (fun _ => cn oo true) h

variable {χ : Sieve K} {e : Bool}
variable (s : {L : St} → (f : L → St.dbl K) → (χ.box e).mem f → Bs H A L)
variable (hs : ∀ {L M : St} (f : L → St.dbl K) (g : M → L) (m) (m'), (s f m).res g = s (f ∘ g) m')

/-- The given side. -/
def st : Bs H A K := s (side e id) (.inr fun _ => rfl)

theorem bx {f : L → K} (h : χ.mem f) : (χ.box e).mem (up f) := .inl (χ.comp pr h)

open Classical in
/-- The holonomy along the line of a point. -/
noncomputable def hh (x : K) : H :=
  if h : χ.mem (one x) then (s (up (one x)) (bx h)).g (cn oo e) (cn oo !e) else 1

open Classical in
/-- The numbers on the prisms. -/
noncomputable def kk (x y : K) : A :=
  if h : χ.mem (two x y) then
    (s (up (two x y)) (bx h)).prism (cn (cn oo false) e) (cn (cn oo false) !e)
      (cn (cn oo true) e) (cn (cn oo true) !e)
  else 0

/-- The composite. -/
noncomputable def out : Bs H A K where
  g := fun x y => (hh s x)⁻¹ * (st s).g x y * hh s y
  c := fun x y z => (hh s x)⁻¹ • ((st s).c x y z -
    ((st s).g x y • kk s y z - kk s x z + kk s x y))
  gg := fun x y z => by rw [← (st s).gg x y z]; group
  cc := fun x y z w => by
    have h := (st s).cc x y z w
    have h' := (st s).gg x y z
    rw [smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_smul, ← smul_sub, ← smul_add,
      ← smul_sub]
    refine (congrArg _ ?_).trans (smul_zero _)
    simp only [smul_sub, smul_add, smul_smul, h']
    refine Eq.trans ?_ h
    abel

include hs
theorem hh_eq {f : L → K} (h : χ.mem f) (x : L) :
    hh s (f x) = (s (up f) (bx h)).g (cn x e) (cn x !e) := by
  have h' : χ.mem (one (f x)) := χ.comp (one x) h
  refine (dif_pos h').trans ?_
  have := hs (up f) (up (one x)) (bx h) (bx h')
  exact congrArg (fun b => b.g (cn oo e) (cn oo !e)) this.symm

theorem kk_eq {f : L → K} (h : χ.mem f) (x y : L) :
    kk s (f x) (f y) = (s (up f) (bx h)).prism (cn x e) (cn x !e) (cn y e) (cn y !e) := by
  have h' : χ.mem (two (f x) (f y)) := by rw [← comp_two]; exact χ.comp _ h
  have h'' : χ.mem (f ∘ two x y) := χ.comp _ h
  refine (dif_pos h').trans ?_
  have E : s (up (two (f x) (f y))) (bx h') = s (up (f ∘ two x y)) (bx h'') := by
    congr 1; rw [comp_two]
  refine (congrArg (fun b => b.prism (cn (cn oo false) e) (cn (cn oo false) !e)
      (cn (cn oo true) e) (cn (cn oo true) !e)) E).trans ?_
  exact congrArg (fun b => b.prism (cn (cn oo false) e) (cn (cn oo false) !e)
      (cn (cn oo true) e) (cn (cn oo true) !e)) (hs (up f) (up (two x y)) (bx h) (bx h'')).symm

theorem st_eq {f : L → K} (h : χ.mem f) (x y z : L) :
    (st s).g (f x) (f y) = (s (up f) (bx h)).g (cn x e) (cn y e) ∧
      (st s).c (f x) (f y) (f z) = (s (up f) (bx h)).c (cn x e) (cn y e) (cn z e) := by
  have m : (χ.box e).mem (side e id ∘ f) := .inr fun _ => rfl
  have a := (hs (side e id) f (.inr fun _ => rfl) m).trans (hs (up f) (side e id) (bx h) m).symm
  exact ⟨congrArg (fun b => b.g x y) a, congrArg (fun b => b.c x y z) a⟩

theorem out_ext (f : L → K) (h : χ.mem f) (m) : (out s).res f = s (side (!e) f) m := by
  have a := hs (up f) (side (!e) id) (bx h) m
  refine Eq.trans ?_ a
  let b := s (up f) (bx h)
  refine Bs.ext ?_ ?_
  · funext x y
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (·⁻¹) (hh_eq s hs h x))
      (st_eq s hs h x y y).1) (hh_eq s hs h y)).trans ?_
    have h₁ := b.gg (cn x e) (cn x !e) (cn y !e)
    have h₂ := b.gg (cn x e) (cn y e) (cn y !e)
    refine (mul_assoc _ _ _).trans ((congrArg _ (h₂.trans h₁.symm)).trans ?_)
    exact inv_mul_cancel_left _ _
  · funext x y z
    have E := b.prism_eq (cn x e) (cn x !e) (cn y e) (cn y !e) (cn z e) (cn z !e)
    refine (congrArg₂ (· • ·) (congrArg (·⁻¹) (hh_eq s hs h x)) (Eq.trans ?_ E.symm)).trans
      (inv_smul_smul _ _)
    rw [(st_eq s hs h x y z).1, (st_eq s hs h x y z).2, kk_eq s hs h, kk_eq s hs h, kk_eq s hs h]
omit hs

theorem out_nat (g : L → K) (χ' : Sieve L) (h : ∀ {M : St} (f : M → L), χ'.mem f ↔ χ.mem (g ∘ f))
    (s' : {M : St} → (f : M → St.dbl L) → (χ'.box e).mem f → Bs H A M)
    (hh' : ∀ {M : St} (f : M → St.dbl L) (m) (m'), s' f m = s (up g ∘ f) m')
    (hs : ∀ {L M : St} (f : L → St.dbl K) (g : M → L) (m) (m'), (s f m).res g = s (f ∘ g) m') :
    (out s).res g = out s' := by
  have a : ∀ x, hh s (g x) = hh s' x := fun x => by
    by_cases i : χ'.mem (one x)
    · refine (dif_pos ((h _).1 i)).trans (Eq.trans ?_ (dif_pos i).symm)
      exact congrArg (fun b => b.g (cn oo e) (cn oo !e))
        (hh' (up (one x)) (bx i) (bx (f := g ∘ one x) ((h _).1 i))).symm
    · exact (dif_neg fun j => i ((h _).2 j)).trans
        (show hh s' x = 1 from dif_neg i).symm
  have b : ∀ x y, kk s (g x) (g y) = kk s' x y := fun x y => by
    by_cases i : χ'.mem (two x y)
    · have j := (h _).1 i
      have j' : χ.mem (two (g x) (g y)) := by rw [← comp_two]; exact j
      refine (dif_pos j').trans (Eq.trans ?_ (dif_pos i).symm)
      have E : s (up (two (g x) (g y))) (bx j') = s (up (g ∘ two x y))
          (bx (f := g ∘ two x y) j) := by
        congr 1; rw [comp_two]
      refine (congrArg (fun b => b.prism (cn (cn oo false) e) (cn (cn oo false) !e)
        (cn (cn oo true) e) (cn (cn oo true) !e)) E).trans ?_
      exact congrArg (fun b => b.prism (cn (cn oo false) e) (cn (cn oo false) !e)
        (cn (cn oo true) e) (cn (cn oo true) !e))
        (hh' (up (two x y)) (bx i) (bx (f := g ∘ two x y) j)).symm
    · exact (dif_neg fun j => i ((h _).2 (by rw [comp_two]; exact j))).trans
        (show kk s' x y = 0 from dif_neg i).symm
  have m : (χ.box e).mem (side e id ∘ g) := .inr fun _ => rfl
  have c : (st s).res g = st s' :=
    (hs (side e id) g (.inr fun _ => rfl) m).trans (hh' (side e id) (.inr fun _ => rfl) m).symm
  have c₁ : ∀ x y, (st s).g (g x) (g y) = (st s').g x y := fun x y => congrArg (fun b => b.g x y) c
  have c₂ : ∀ x y z, (st s).c (g x) (g y) (g z) = (st s').c x y z := fun x y z =>
    congrArg (fun b => b.c x y z) c
  refine Bs.ext ?_ ?_
  · funext x y; simp only [out, a, c₁]
  · funext x y z; simp only [out, a, b, c₁, c₂]
end BsComp

variable (H A) in
/-- **The base**, over the point. -/
noncomputable def Bsf : Fm.{v} St.one where
  fam := fun {L} _ => Bs H A L
  res := fun f _ b => b.res f
  res_id := fun _ => rfl
  res_res := fun _ _ _ _ => rfl
  comp := fun _ _ _ s => BsComp.out s.at'
  ext := fun _ _ _ s _ f m => BsComp.out_ext s.at' s.res f m _
  nat := fun _ _ _ s _ g => BsComp.out_nat s.at' g _ (fun _ => Iff.rfl) _ (fun _ _ _ => rfl) s.res

/-! ## The twist -/

/-- The integer of a coordinate. -/
def zz (b : Bool) : ℤ := if b then 1 else 0

/-- Add `a` times the area in the two coordinates. -/
def Bs.tw {K : Type} (a : A) (ha : ∀ h : H, h • a = a) (r s : K → Bool) (b : Bs H A K) :
    Bs H A K where
  g := b.g
  c := fun x y z => b.c x y z + ((zz (r y) - zz (r x)) * (zz (s z) - zz (s y))) • a
  gg := b.gg
  cc := fun x y z w => by
    have h := b.cc x y z w
    rw [smul_add, smul_comm, ha]
    have k : ((zz (r z) - zz (r y)) * (zz (s w) - zz (s z))) -
        ((zz (r z) - zz (r x)) * (zz (s w) - zz (s z))) +
        ((zz (r y) - zz (r x)) * (zz (s w) - zz (s y))) -
        ((zz (r y) - zz (r x)) * (zz (s z) - zz (s y))) = 0 := by ring
    have k' := congrArg (fun n : ℤ => n • a) k
    simp only [sub_smul, add_smul, zero_smul] at k'
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h k').trans (add_zero _))
    abel

theorem Bs.tw_res {K L : Type} (a : A) (ha) (r s : K → Bool) (b : Bs H A K) (f : L → K) :
    (b.tw a ha r s).res f = (b.res f).tw a ha (r ∘ f) (s ∘ f) := rfl

theorem Bs.tw_left {K : Type} (a : A) (ha) (r s : K → Bool) (b : Bs H A K) (h : ∀ x y, r x = r y) :
    b.tw a ha r s = b := by
  refine Bs.ext rfl ?_; funext x y z; simp [Bs.tw, h x y]
theorem Bs.tw_right {K : Type} (a : A) (ha) (r s : K → Bool) (b : Bs H A K) (h : ∀ x y, s x = s y) :
    b.tw a ha r s = b := by
  refine Bs.ext rfl ?_; funext x y z; simp [Bs.tw, h y z]

end ComputationalPaths.DependentPath.Corner
