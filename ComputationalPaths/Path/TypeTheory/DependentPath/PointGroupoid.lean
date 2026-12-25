/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells
import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of the points of a type

The points of a type `X` in a world `Δ` form a groupoid: an arrow from `a` to `b` is a path term of
type `.id X a b`, up to connection.  This is a tool to cancel paths.  A statement that two
composites of paths are connected becomes an equation between arrows (`World.cl_eq_iff`), where the
simplifier knows the laws.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- A point of the type `X` in the world `Δ`. -/
structure World.Pt (Δ : World S R) (X : Ty S) : Type u where
  /-- The term. -/
  tm : Tm S
  /-- It has the type `X`. -/
  ok : Δ.Has tm X

namespace World

variable {Δ : World S R} {X : Ty S} {a b c p p' q : Tm S}

/-- Path terms between two points, up to connection. -/
instance Pt.rel (a b : Δ.Pt X) : Setoid { p : Tm S // Δ.Has p (.id X a.tm b.tm) } where
  r p q := Connected R Δ.ctx (.id X a.tm b.tm) p.1 q.1
  iseqv := ⟨fun p => .self p.2, fun e => e.flip, fun e e' => e.then e'⟩

/-- The groupoid of the points of `X`. -/
instance Pt.groupoid : Groupoid (Δ.Pt X) where
  Hom a b := Quotient (Pt.rel a b)
  id a := Quotient.mk _ ⟨.refl a.tm, .refl a.ok.regular.2 a.ok⟩
  comp := Quotient.map₂ (fun p q => ⟨_, p.2.trans₂ q.2⟩) fun _ _ e _ _ e' => Connected.trans₂ e e'
  inv := Quotient.map (fun p => ⟨_, p.2.symm₂⟩) fun _ _ e => Connected.symm₂ e
  id_comp := by rintro _ _ ⟨p⟩; exact Quotient.sound (Connected.refl_trans₂ p.2)
  comp_id := by rintro _ _ ⟨p⟩; exact Quotient.sound (Connected.trans_refl₂ p.2)
  assoc := by
    rintro _ _ _ _ ⟨p⟩ ⟨q⟩ ⟨r⟩; exact Quotient.sound (Connected.assoc₂ p.2 q.2 r.2)
  inv_comp := by rintro _ _ ⟨p⟩; exact Quotient.sound (Connected.symm_trans₂ p.2)
  comp_inv := by rintro _ _ ⟨p⟩; exact Quotient.sound (Connected.trans_symm₂ p.2)

/-- The arrow of a path term. -/
def cl (h : Δ.Has p (.id X a b)) :
    (⟨a, h.regular.2.id_inv.2.1⟩ : Δ.Pt X) ⟶ ⟨b, h.regular.2.id_inv.2.2⟩ :=
  Quotient.mk _ ⟨p, h⟩

/-- Path terms have the same arrow exactly when they are connected. -/
theorem cl_eq_iff (h : Δ.Has p (.id X a b)) (h' : Δ.Has p' (.id X a b)) :
    cl h = cl h' ↔ Connected R Δ.ctx (.id X a b) p p' :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem _root_.ComputationalPaths.DependentPath.Connected.cl_eq
    (e : Connected R Δ.ctx (.id X a b) p p') : cl e.has.1 = cl e.has.2 :=
  (cl_eq_iff _ _).2 e

theorem cl_trans (hp : Δ.Has p (.id X a b)) (hq : Δ.Has q (.id X b c))
    (h : Δ.Has (Tm.trans X a b c p q) (.id X a c)) : cl h = cl hp ≫ cl hq := rfl

theorem cl_symm (hp : Δ.Has p (.id X a b)) (h : Δ.Has (Tm.symm X a b p) (.id X b a)) :
    cl h = Groupoid.inv (cl hp) := rfl

theorem cl_refl (h : Δ.Has (.refl a) (.id X a a)) :
    cl h = 𝟙 (⟨a, h.regular.2.id_inv.2.1⟩ : Δ.Pt X) := rfl

/-- Every arrow is the arrow of a path term. -/
theorem exists_cl {a b : Δ.Pt X} (f : a ⟶ b) : ∃ p, ∃ h : Δ.Has p (.id X a.tm b.tm), cl h = f :=
  Quotient.inductionOn f fun p => ⟨p.1, p.2, rfl⟩

end World

end ComputationalPaths.DependentPath
