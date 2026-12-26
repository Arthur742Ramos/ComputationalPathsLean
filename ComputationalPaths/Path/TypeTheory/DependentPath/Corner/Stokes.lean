/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Base
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundPaths

/-!
# The numbers on a cube, and the line over a transport

* `Bs.stokes`: for a cube in the base, the signed sum of the numbers on its six sides is zero.
* `Fm.fl`: a section over a line of types with a given start.  Its end is the transport
  (`Fm.fl_right`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
variable {K L M N : St}

section Stokes
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]

/-- **The six faces of a cube.** -/
theorem Bs.stokes {K : Type} (b : Bs H A K) (p : Bool → Bool → Bool → K) :
    (b.g (p false false false) (p true false false) •
        b.prism (p true false false) (p true false true) (p true true false) (p true true true) -
      b.prism (p false false false) (p false false true) (p false true false) (p false true true)) -
    (b.g (p false false false) (p false true false) •
        b.prism (p false true false) (p false true true) (p true true false) (p true true true) -
      b.prism (p false false false) (p false false true) (p true false false) (p true false true)) +
    (b.g (p false false false) (p false false true) •
        b.prism (p false false true) (p false true true) (p true false true) (p true true true) -
      b.prism (p false false false) (p false true false) (p true false false) (p true true false))
      = 0 := by
  have h := fun y z => b.cc (p false false false) y z (p true true true)
  have h₁ := h (p true false false) (p true true false)
  have h₂ := h (p true false false) (p true false true)
  have h₃ := h (p false true false) (p true true false)
  have h₄ := h (p false true false) (p false true true)
  have h₅ := h (p false false true) (p true false true)
  have h₆ := h (p false false true) (p false true true)
  simp only [Bs.prism, smul_sub]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) h₁ h₂)
    (congrArg₂ (· - ·) h₃ h₄)) (congrArg₂ (· - ·) h₆ h₅)).trans (by simp))
  abel

theorem Bs.prism_self {K : Type} (b : Bs H A K) (x : K) : b.prism x x x x = 0 := sub_self _
end Stokes

/-! ## The canonical section over a line -/

/-- The section over a line of types with a given start. -/
noncomputable def Fm.fl (Z : Fm.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).toPre) :
    Sec Z.toPre where
  val := fun x => Z.res (gr₀ x) (Z.fill (up (pr ∘ x)) .bot false (.start (d.val (pr ∘ x))))
  res := fun f x => by
    have E : Z.res (up f) (Z.fill (up (pr ∘ x)) .bot false (.start (d.val (pr ∘ x)))) =
        Z.fill (up (pr ∘ x ∘ f)) .bot false (.start (d.val (pr ∘ x ∘ f))) :=
      Z.fill_nat f (fun _ => Iff.rfl) fun g i j => by
        have e := d.res f (pr ∘ x)
        exact congrArg (Z.tp (congrArg (up ((pr ∘ x) ∘ f) ∘ ·) (side_eq (i.resolve_left id))))
          ((congrArg (Z.res (pr ∘ g)) e.symm).trans (Z.res_res _ _ _))
    refine (Z.res_res _ _ _).trans (Eq.trans ?_ (congrArg (Z.res (gr₀ (x ∘ f))) E))
    exact (Z.res_res (up f) (gr₀ (x ∘ f)) _).symm

theorem Fm.fl_sub (Z : Fm.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).toPre) (f : L → K) :
    (Z.fl d).sub (up f) = Fm.fl (Z.sub (up f)) (d.sub f) := rfl

theorem Fm.fl_left (Z : Fm.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).toPre) :
    (Z.fl d).sub (side false id) = d := by
  refine Sec.ext ?_
  refine (Z.fill_ext _ .bot false _ (side false id) (.inr fun _ => rfl)).trans ?_
  exact Z.res_id (x := side false id) (d.val id)

theorem Fm.fl_right (Z : Fm.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).toPre) :
    (Z.fl d).sub (side true id) = Z.tr d := Sec.ext (Z.fill_end _ .bot false _)

theorem Fm.fl_congr {Z Z' : T.{u} (St.dbl K)} (h : Z = Z')
    {d : Sec (Z.sub (side false id)).fm.toPre}
    {d' : Sec (Z'.sub (side false id)).fm.toPre} (k : Dv.mk _ d = ⟨_, d'⟩) :
    Dv.mk Z (Z.fm.fl d) = ⟨Z', Z'.fm.fl d'⟩ := by subst h; rw [Dv.inj k]

theorem line_val {X : Fm.{u} K} {a b : Sec X.toPre} (p : Sec (X.path a b).toPre) :
    (line p).val id = (p.val id).1 :=
  congrArg (fun p : Sec (X.path a b).toPre => (p.val id).1) (ofLine_line p)

end ComputationalPaths.DependentPath.Corner
