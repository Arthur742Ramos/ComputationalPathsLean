/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseRigid
import Mathlib.Logic.Small.Basic

/-!
# The right values of a small type form a small set

A value of a point of the universe is a set, so values live one universe higher than these sets.
But the right values of a type without `univ` form a set of the lower universe, up to a bijection
(`Code.Good.small`).  So they can be the elements of a point of the universe.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c : Stage S}

namespace Code

/-- **The right values of a small type form a small set.** -/
theorem Good.small {T : Code c} (hT : T.Good) (h : T.ty.IsSmall) (c' : Stage S) (ρ : Map c' c)
    (t : Tm S) : Small.{max u 1} {x : Value c' // T.Rt c' ρ t x} := by
  induction T generalizing c' t with
  | univ => exact h.elim
  | base =>
      choose f hf using fun x : {x : Value c' // Code.base.Rt c' ρ t x} => x.2
      refine small_of_injective (β := ULift.{max u 1} (Spots c'.world c'.corners))
        (f := fun x => ⟨f x⟩) fun x y e => ?_
      have e := congrArg ULift.down e
      exact Subtype.ext ((hf x).1.trans ((congrArg Value.dots e).trans (hf y).1.symm))
  | fam F a =>
      have : Subsingleton {x : Value c' // (Code.fam F a).Rt c' ρ t x} :=
        ⟨fun x y => Subtype.ext (x.2.2.trans y.2.2.symm)⟩
      infer_instance
  | el C =>
      choose f hf using fun x : {x : Value c' // (Code.el C).Rt c' ρ t x} => x.2
      choose g hg p hp e using fun x => (hf x).2
      refine small_of_injective (β := Σ g : World.Hom c'.world (_ : World S X.rel),
          ∀ k : c'.corners, (C.sys (ρ.fn k)).el g) (f := fun x => ⟨g x, p x⟩) fun x y e' => ?_
      refine Subtype.ext ((hf x).1.trans (Eq.trans (congrArg Value.elt ?_) (hf y).1.symm))
      rw [e x, e y]
      exact congrArg (fun q : Σ g : World.Hom c'.world (_ : World S X.rel),
        ∀ k : c'.corners, (C.sys (ρ.fn k)).el g => fun Δ'' θ k =>
          (C.sys (ρ.fn k)).trace (q.2 k) Δ'' θ) e'
  | nat =>
      choose f hf using fun x : {x : Value c' // Code.nat.Rt c' ρ t x} => x.2
      refine small_of_injective (β := ULift.{max u 1} Nat) (f := fun x => ⟨f x⟩) fun x y e => ?_
      exact Subtype.ext ((hf x).1.trans ((congrArg Value.num (congrArg ULift.down e)).trans
        (hf y).1.symm))
  | sig A B₀ B ih ih' =>
      have hA := ih hT.1 h.1
      have hB : ∀ (y : {y // A.Rt c' ρ (.fst t) y}),
          Small.{max u 1} {z // (B c' ρ (.fst t) y.1).Rt c' (.id c') (.snd t) z} := fun y => by
        obtain ⟨g, e, -⟩ := hT.2 _ _ _ _ y.2
        exact ih' _ _ _ _ g (by rw [e]; exact h.2.subst _) _ _ _
      have := hA c' ρ (.fst t)
      choose y z e hy hz using fun x : {x : Value c' // (Code.sig A B₀ B).Rt c' ρ t x} => x.2.2
      refine small_of_injective (β := Σ y : {y // A.Rt c' ρ (.fst t) y},
        {z // (B c' ρ (.fst t) y.1).Rt c' (.id c') (.snd t) z})
          (f := fun x => ⟨⟨y x, hy x⟩, ⟨z x, hz x⟩⟩) fun x x' e' => ?_
      refine Subtype.ext ((e x).trans (Eq.trans ?_ (e x').symm))
      exact congrArg (fun q : Σ y : {y // A.Rt c' ρ (.fst t) y},
        {z // (B c' ρ (.fst t) y.1).Rt c' (.id c') (.snd t) z} => Value.pair q.1.1 q.2.1) e'
  | id A a b x y ih =>
      have := ih hT.1 h c'.sq (ρ.comp c'.pr) (b.subst ρ.sub)
      choose z e hz _ using fun x' : {x' : Value c' // (Code.id A a b x y).Rt c' ρ t x'} => x'.2.2
      refine small_of_injective (β := {z // A.Rt c'.sq (ρ.comp c'.pr) (b.subst ρ.sub) z})
          (f := fun x => ⟨z x, hz x⟩) fun x x' e' => ?_
      exact Subtype.ext ((e x).trans ((congrArg (fun q : {z // _} => Value.path q.1) e').trans
        (e x').symm))
  | pi A B₀ B ih ih' =>
      let Arg := Σ (c'' : Stage S) (τ : Map c'' c') (a : Tm S), {v // A.Rt c'' (ρ.comp τ) a v}
      let Res : Arg → Type _ := fun q => {w // (B q.1 (ρ.comp q.2.1) q.2.2.1 q.2.2.2.1).Rt q.1
        (.id q.1) (.app (t.subst q.2.1.sub) q.2.2.1) w}
      have hA : ∀ (c'' : Stage S) (τ : Map c'' c') (a : Tm S),
          Small.{max u 1} {v // A.Rt c'' (ρ.comp τ) a v} := fun c'' τ a => ih hT.1 h.1 _ _ _
      have hB : ∀ q : Arg, Small.{max u 1} (Res q) := fun q => by
        obtain ⟨g, e, -⟩ := hT.2 _ _ _ _ q.2.2.2.2
        exact ih' _ _ _ _ g (by rw [e]; exact h.2.subst _) _ _ _
      have hArg : Small.{max u 1} Arg := inferInstance
      choose f hf using fun (x : {x : Value c' // (Code.pi A B₀ B).Rt c' ρ t x}) (q : Arg) =>
        IsFn.exists x.2 q.2.2.2.2
      refine small_of_injective (β := ∀ q : Arg, Res q) (f := fun x q => ⟨f x q, (hf x q).2⟩)
        fun x x' e' => ?_
      refine Subtype.ext (Value.fn_ext (IsFn.shape x.2) (IsFn.shape x'.2) fun c'' τ a v w => ?_)
      have key : ∀ q : Arg, f x q = f x' q := fun q => congrArg Subtype.val (congrFun e' q)
      constructor
      · intro H
        let q : Arg := ⟨c'', τ, a, v, IsFn.arg x.2 H⟩
        rw [IsFn.unique x.2 H (hf x q).1, key q]; exact (hf x' q).1
      · intro H
        let q : Arg := ⟨c'', τ, a, v, IsFn.arg x'.2 H⟩
        rw [IsFn.unique x'.2 H (hf x' q).1, ← key q]; exact (hf x q).1

end Code

end ComputationalPaths.DependentPath
