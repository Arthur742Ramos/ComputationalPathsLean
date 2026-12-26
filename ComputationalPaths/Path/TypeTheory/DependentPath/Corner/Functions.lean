/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Pairs

/-!
# Functions

The type of functions `Fm.pi` has composition.  The argument is carried backwards along the line,
and then the values are composed in the family over it.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

section
variable (X : Fm.{u} K)

/-- The lift of an element along a line, from the side `i`. -/
def Fm.lift (γ : St.dbl L → K) (i : Bool) (a : X.fam (γ ∘ side i id)) : X.fam γ :=
  X.fill γ .bot i (.start a)

theorem Fm.lift_side (γ : St.dbl L → K) (i : Bool) (a : X.fam (γ ∘ side i id)) :
    X.res (side i id) (X.lift γ i a) = a := by
  have m : (Sieve.bot.box i).mem (side (K := L) i id) := Or.inr fun _ => rfl
  exact (X.fill_ext γ .bot i (.start a) _ m).trans (X.res_id a)

theorem Fm.lift_nat (γ : St.dbl L → K) (i : Bool) (a : X.fam (γ ∘ side i id)) (g : M → L)
    (a' : X.fam (γ ∘ up g ∘ side i id)) (h : a' = X.res g a) :
    X.res (up g) (X.lift γ i a) = X.lift (γ ∘ up g) i a' := by
  subst h
  refine X.fill_nat g (fun _ => Iff.rfl) fun f m m' => ?_
  exact congrArg (X.tp (congrArg (γ ∘ up g ∘ ·) (side_eq (m.resolve_left id))))
    (X.res_res g (pr ∘ f) a)

end

/-- Functions, without composition. -/
@[reducible] def Pre.pi (X : Pre.{u} K) (Y : Fam X) : Pre.{u} K where
  fam := fun {L} x => {φ : ({M : St} → (f : M → L) → (u : X.fam (x ∘ f)) → Y.D (x ∘ f) u) //
    ∀ {M N : St} (f : M → L) (g : N → M) (u : X.fam (x ∘ f)) (u' : X.fam (x ∘ f ∘ g))
      (h : u' = X.res g u), Y.rs g h (φ f u) = φ (f ∘ g) u'}
  res := fun f _ φ => ⟨fun g u => φ.1 (f ∘ g) u, fun g h u u' k => φ.2 (f ∘ g) h u u' k⟩
  res_id := fun _ => rfl
  res_res := fun _ _ _ _ => rfl

namespace PiComp
variable (X : Fm.{u} K) (Y : Fam X.toPre) {γ : St.dbl L → K} {χ : Sieve L} {e : Bool}
variable (s : Pt (X.toPre.pi Y) γ (χ.box e))

/-- The argument, carried along the line. -/
def arg (γ : St.dbl L → K) (e : Bool) (g : M → L) (u : X.fam (γ ∘ side (!e) g)) :
    X.fam (γ ∘ up g) := X.lift (γ ∘ up g) (!e) u

theorem arg_side (g : M → L) (u : X.fam (γ ∘ side (!e) g)) :
    u = X.res (side (!e) id) (arg X γ e g u) := (X.lift_side (γ ∘ up g) (!e) u).symm

theorem arg_nat (g : M → L) (u : X.fam (γ ∘ side (!e) g)) (h : N → M)
    (u' : X.fam (γ ∘ side (!e) (g ∘ h))) (k : u' = X.res h u) :
    arg X γ e (g ∘ h) u' = X.res (up h) (arg X γ e g u) :=
  (X.lift_nat (γ ∘ up g) (!e) u h u' k).symm

theorem app_congr {L : St} {x : L → K} {φ ψ : (X.toPre.pi Y).fam x} (h : φ = ψ) {M : St}
    (f : M → L) (u : X.fam (x ∘ f)) : φ.1 f u = ψ.1 f u := by subst h; rfl

theorem mv_app {L : St} {x : L → K} (φ : (X.toPre.pi Y).fam x) {u z : X.fam x} (k : u = z) :
    Y.mv k.symm (φ.1 id z) = φ.1 id u := by subst k; rfl

/-- The given values. -/
def val (g : M → L) (w : X.fam (γ ∘ up g)) : Fam.Pt Y w ((χ.pull g).box e) where
  at' := fun f m => (s.at' (up g ∘ f) m).1 id (X.res f w)
  res := fun f h m m' => by
    refine ((s.at' (up g ∘ f) m).2 id h _ _ (X.res_res f h w).symm).trans ?_
    exact app_congr X Y (s.res (up g ∘ f) h m m') id (X.res (f ∘ h) w)

/-- The composite. -/
def out : (X.toPre.pi Y).fam (γ ∘ side (!e) id) :=
  ⟨fun g u => Y.cmp (arg X γ e g u) (χ.pull g) e (val X Y s g _) (arg_side X g u),
    fun g h u u' k => by
      refine Y.cmp_nat (arg X γ e g u) (χ.pull g) e (val X Y s g _) (arg_side X g u) h k
        (arg_nat X g u h u' k) (arg_side X (g ∘ h) u') (val X Y s (g ∘ h) _) fun f i j => ?_
      have q := congrArg (X.res f) (arg_nat X g u h u' k)
      have q' := q.trans (X.res_res (up h) f _)
      change HEq ((s.at' (up g ∘ up h ∘ f) i).1 id _) ((s.at' (up g ∘ up h ∘ f) j).1 id _)
      exact q' ▸ HEq.rfl⟩

end PiComp

/-- **Functions.** -/
def Fm.pi (X : Fm.{u} K) (Y : Fam X.toPre) : Fm.{u} K where
  toPre := X.toPre.pi Y
  comp := fun γ χ e s => PiComp.out X Y s
  ext := fun γ χ e s M f m => Subtype.ext <| by
    funext N g u
    have m' : (χ.pull (f ∘ g)).mem (id : N → N) := χ.comp g m
    have m₁ : (χ.box e).mem (side (!e) f) := Or.inl m
    have m₂ : (χ.box e).mem (side (!e) f ∘ g) := Or.inl m'
    have k := PiComp.arg_side X (γ := γ) (e := e) (f ∘ g) u
    have E := Y.cmp_ext _ _ e (PiComp.val X Y s (f ∘ g) _) k id m' (X.res_id u).symm k.symm
    refine (Y.rs_id _ _).symm.trans (E.trans ?_)
    refine Eq.trans ?_ (PiComp.app_congr X Y (s.res (side (!e) f) g m₁ m₂) id u).symm
    exact PiComp.mv_app X Y (s.at' (side (!e) f ∘ g) m₂) k
  nat := fun γ χ e s M g => rfl

theorem Fm.pi_sub (X : Fm.{u} K) (Y : Fam X.toPre) (f : L → K) :
    (X.pi Y).sub f = (X.sub f).pi (Y.sub f) := rfl

end ComputationalPaths.DependentPath.Corner
