/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseFibres

/-!
# Elements at several corners

A point of the universe at several corners is a set for each corner, with bijections between them
(`Corners (meanings S R)`).  A value of an element of this point is an element of each of the sets,
and the bijections send these elements to each other (`IsElt`).

The value also keeps the restrictions of the elements to all later worlds (`SetSystem.trace`).  So a
value can be restricted without the point that it belongs to.

Elements at one corner give elements at all corners (`IsElt.extend`), and elements over an end of a
path give elements over the path (`IsElt.lift`), in both cases in one way.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
  {Γ Γ' Δ Δ' Δ'' : World S R}

/-- An element of some set. -/
abbrev Elem : Type (v + 1) := Σ P : Type v, P

namespace SetSystem

/-- All restrictions of an element. -/
def trace (E : SetSystem.{u, v} Γ) {ρ : World.Hom Δ Γ} (x : E.el ρ) (Δ' : World S R)
    (θ : World.Hom Δ' Δ) : Elem.{v} := ⟨E.el (ρ.comp θ), E.res θ rfl x⟩

variable (E : SetSystem.{u, v} Γ) {ρ : World.Hom Δ Γ}

theorem elem_eq {ρ ρ' : World.Hom Δ Γ} (h : ρ = ρ') {x : E.el ρ} {y : E.el ρ'} (e : HEq x y) :
    (⟨E.el ρ, x⟩ : Elem.{v}) = ⟨E.el ρ', y⟩ := by subst h; cases e; rfl

theorem elem_id (x : E.el ρ) : E.trace x Δ (.id Δ) = ⟨E.el ρ, x⟩ := by
  refine E.elem_eq (World.Hom.comp_id ρ) ?_
  have h := E.res_heq (.id Δ) rfl (World.Hom.comp_id ρ) rfl (HEq.refl x)
  exact h.trans (heq_of_eq (E.res_id _ x))

theorem elem_inj {x y : E.el ρ} (h : (⟨E.el ρ, x⟩ : Elem.{v}) = ⟨E.el ρ, y⟩) : x = y := by
  cases h; rfl

theorem trace_inj {x y : E.el ρ} (h : E.trace x = E.trace y) : x = y := by
  have := congrFun (congrFun h Δ) (.id Δ)
  rw [elem_id, elem_id] at this
  exact E.elem_inj this

theorem trace_congr {ρ' : World.Hom Δ Γ} (h : ρ = ρ') {x : E.el ρ} {y : E.el ρ'} (e : HEq x y) :
    E.trace x = E.trace y := by subst h; cases e; rfl

theorem trace_res (x : E.el ρ) (σ : World.Hom Δ' Δ) {ρ' : World.Hom Δ' Γ} (h : ρ.comp σ = ρ') :
    E.trace (E.res σ h x) = fun Δ'' θ => E.trace x Δ'' (σ.comp θ) := by
  subst h
  funext Δ'' θ
  refine E.elem_eq (World.Hom.assoc _ _ _) ?_
  have e := E.res_res σ θ rfl rfl (World.Hom.assoc ρ σ θ).symm x
  rw [e]
  exact E.res_heq (σ.comp θ) _ _ rfl HEq.rfl |>.trans (by
    exact res_end E x (σ.comp θ) (World.Hom.assoc ρ σ θ).symm)
where
  res_end {Δ Δ'' : World S R} (E : SetSystem.{u, v} Γ) {ρ : World.Hom Δ Γ} (x : E.el ρ)
      (σ : World.Hom Δ'' Δ) {ρ' : World.Hom Δ'' Γ} (h : ρ.comp σ = ρ') :
      HEq (E.res σ h x) (E.res σ rfl x) := by subst h; rfl

theorem trace_pull (f : World.Hom Γ' Γ) {ρ : World.Hom Δ Γ'} (x : E.el (f.comp ρ)) :
    ((pull f).obj E).trace (ρ := ρ) x = E.trace x := by
  funext Δ'' θ
  refine E.elem_eq (World.Hom.assoc _ _ _).symm ?_
  exact (trace_res.res_end E x θ _).trans HEq.rfl

end SetSystem

/-! ## Elements of a point of the universe -/

section Elements

variable {K K' K'' : Type}

/-- The set at a corner. -/
abbrev Corners.sys (C : Corners (meanings.{u, v} S R) Δ K) (k : K) :
    SetSystem.{u, v} (Δ.elems C.pt.2) := C.obj k

/-- The bijection between the sets at two corners. -/
abbrev Corners.arrow (C : Corners (meanings.{u, v} S R) Δ K) (k l : K) : C.sys k ⟶ C.sys l :=
  C.map k l

theorem Corners.arrow_comp (C : Corners (meanings.{u, v} S R) Δ K) (k l m : K)
    {g : World.Hom Δ' (Δ.elems C.pt.2)} (x : (C.sys k).el g) :
    (C.arrow l m).fn ((C.arrow k l).fn x) = (C.arrow k m).fn x := by
  rw [← SetSystem.comp_fn]
  exact congrArg (fun φ : C.sys k ⟶ C.sys m => φ.fn x) (C.map_comp k l m)

theorem Corners.arrow_self (C : Corners (meanings.{u, v} S R) Δ K) (k : K)
    {g : World.Hom Δ' (Δ.elems C.pt.2)} (x : (C.sys k).el g) : (C.arrow k k).fn x = x :=
  congrArg (fun φ : C.sys k ⟶ C.sys k => φ.fn x) (C.map_self k)

/-- The raw values of elements at the corners `K` in the world `Δ`. -/
abbrev EltVal (Δ : World S R) (K : Type) : Type _ :=
  ∀ Δ' : World S R, World.Hom Δ' Δ → K → Elem.{v}

/-- Restriction of raw values. -/
def EltVal.res (x : EltVal.{u, v} Δ K) (σ : World.Hom Δ' Δ) (g : K' → K) : EltVal.{u, v} Δ' K' :=
  fun Δ'' θ k => x Δ'' (σ.comp θ) (g k)

/-- `x` is the value of the element `t` of the point that is given by `C`, restricted along `ρ` and
to the corners `f k`. -/
def IsElt (C : Corners (meanings.{u, v} S R) Δ K) (ρ : World.Hom Δ' Δ) (f : K' → K) (t : Tm S)
    (x : EltVal.{u, v} Δ' K') : Prop :=
  ∃ g : World.Hom Δ' (Δ.elems C.pt.2), g.sub = cons t ρ.sub ∧
    ∃ p : ∀ k, (C.sys (f k)).el g, (∀ k l, (C.arrow (f k) (f l)).fn (p k) = p l) ∧
      x = fun Δ'' θ k => (C.sys (f k)).trace (p k) Δ'' θ

namespace IsElt

variable {C : Corners (meanings.{u, v} S R) Δ K} {ρ : World.Hom Δ' Δ} {f : K' → K} {t : Tm S}
  {x y : EltVal.{u, v} Δ' K'}

theorem has (H : IsElt C ρ f t x) : Δ'.Has t (.el (C.pt.1.subst ρ.sub)) := by
  obtain ⟨g, eg, -⟩ := H
  obtain ⟨ht, -⟩ := World.Hom.eq_into C.pt.2 g
  have e : ((World.Hom.drop _).comp g).sub = ρ.sub := by
    funext i; exact congrFun eg (i + 1)
  rw [eg] at ht
  have : Δ'.Has t (.el (C.pt.1.subst ((World.Hom.drop _).comp g).sub)) := ht
  rwa [e] at this

theorem res (H : IsElt C ρ f t x) (σ : World.Hom Δ'' Δ') (g : K'' → K') :
    IsElt C (ρ.comp σ) (f ∘ g) (t.subst σ.sub) (x.res σ g) := by
  obtain ⟨m, em, p, hp, rfl⟩ := H
  refine ⟨m.comp σ, ?_, fun k => (C.sys (f (g k))).res σ rfl (p (g k)), fun k l => ?_, ?_⟩
  · funext i
    change (m.sub i).subst σ.sub = _
    rw [em]; cases i <;> rfl
  · dsimp only [Function.comp]; rw [(C.arrow _ _).res, hp]
  · funext Δ₃ θ k
    exact (congrFun (congrFun ((C.sys (f (g k))).trace_res (p (g k)) σ rfl) Δ₃) θ).symm

/-- The elements of a restricted point. -/
theorem res_iff {Γ : World S R} {σ : World.Hom Δ Γ} {h : K → K''}
    {C : Corners (meanings.{u, v} S R) Γ K''} :
    IsElt ((C.res σ).along h) ρ f t x ↔ IsElt C (σ.comp ρ) (h ∘ f) t x := by
  let κ : World.Hom (Δ.elems ((meanings.{u, v} S R).pt σ C.pt).2) (Γ.elems C.pt.2) :=
    World.Hom.elemsMap C.pt.2 σ _ rfl
  have eκ : ∀ m : World.Hom Δ' (Δ.elems ((meanings.{u, v} S R).pt σ C.pt).2),
      m.sub = cons t ρ.sub → (κ.comp m).sub = cons t (σ.comp ρ).sub := fun m em => by
    have eκ : κ.sub = lift σ.sub := World.Hom.elemsMap_sub C.pt.2 σ _ rfl
    refine (congrArg₂ (fun (σ τ : Nat → Tm S) i => (σ i).subst τ) eκ em).trans (funext fun i => ?_)
    rcases i with _ | i
    · rfl
    · change (σ.sub i).wk.subst _ = (σ.sub i).subst _
      rw [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst]; rfl
  constructor
  · rintro ⟨m, em, p, hp, rfl⟩
    refine ⟨κ.comp m, eκ m em, p, hp, ?_⟩
    funext Δ₃ θ k
    exact congrFun (congrFun ((C.sys (h (f k))).trace_pull κ (ρ := m) (p k)) Δ₃) θ
  · intro H
    have ht := H.has
    obtain ⟨m', em', p, hp, rfl⟩ := H
    have ht' : Δ'.Has t (.el (((meanings.{u, v} S R).pt σ C.pt).1.subst ρ.sub)) := by
      rw [World.Hom.subst_comp] at ht; exact ht
    let m := World.Hom.into ((meanings.{u, v} S R).pt σ C.pt).2 ρ ht'
    obtain rfl : κ.comp m = m' := World.Hom.ext ((eκ m rfl).trans em'.symm)
    refine ⟨m, rfl, p, hp, ?_⟩
    funext Δ₃ θ k
    exact (congrFun (congrFun ((C.sys (h (f k))).trace_pull κ (ρ := m) (p k)) Δ₃) θ).symm

/-- **An element is determined by its value at one corner.** -/
theorem ext_at (H : IsElt C ρ f t x) (H' : IsElt C ρ f t y) (k₀ : K')
    (h : ∀ Δ'' θ, x Δ'' θ k₀ = y Δ'' θ k₀) : x = y := by
  obtain ⟨m, em, p, hp, rfl⟩ := H
  obtain ⟨m', em', p', hp', rfl⟩ := H'
  obtain rfl : m = m' := World.Hom.ext (em.trans em'.symm)
  have e := (C.sys (f k₀)).trace_inj (x := p k₀) (y := p' k₀) (funext fun Δ'' => funext (h Δ''))
  obtain rfl : p = p' := funext fun k => by rw [← hp k₀, e, hp']
  rfl

/-- Such an element is determined by its restriction to some corners. -/
theorem ext [Nonempty K''] (H : IsElt C ρ f t x) (H' : IsElt C ρ f t y) (g : K'' → K')
    (h : (fun Δ'' θ k => x Δ'' θ (g k)) = fun Δ'' θ k => y Δ'' θ (g k)) : x = y :=
  H.ext_at H' (g (Classical.arbitrary K'')) fun Δ'' θ =>
    congrFun (congrFun (congrFun h Δ'') θ) _

/-- **An element at some corners comes from an element at all corners.** -/
theorem extend [Nonempty K''] {g : K'' → K'} {x : EltVal.{u, v} Δ' K''}
    (H : IsElt C ρ (f ∘ g) t x) :
    ∃ y, IsElt C ρ f t y ∧ (fun Δ'' θ k => y Δ'' θ (g k)) = x := by
  obtain ⟨m, em, p, hp, rfl⟩ := H
  let k₀ : K'' := Classical.arbitrary K''
  refine ⟨_, ⟨m, em, fun k => (C.arrow (f (g k₀)) (f k)).fn (p k₀),
    fun k l => C.arrow_comp _ _ _ _, rfl⟩, ?_⟩
  funext Δ'' θ k
  exact congrArg (fun z => (C.sys (f (g k))).trace z Δ'' θ) (hp k₀ k)

section Path

variable {A : Ty S} {a b p : Tm S} {h : Δ.Has a A} (hp : Δ.Has p (.id A a b))
  {C : Corners (meanings.{u, v} S R) (Δ.path h) K}

/-- Two elements over a path are equal if their restrictions to an end are. -/
theorem path_ext {x y : EltVal.{u, v} (Δ.path h) K'} (H : IsElt C (.id _) f t x)
    (H' : IsElt C (.id _) f t y) (e : x.res (.at h hp) id = y.res (.at h hp) id) : x = y := by
  obtain ⟨m, em, q, hq, rfl⟩ := H
  obtain ⟨m', em', q', hq', rfl⟩ := H'
  obtain rfl : m = m' := World.Hom.ext (em.trans em'.symm)
  obtain rfl : q = q' := funext fun k => by
    refine (C.sys (f k)).res_inj h hp rfl ((C.sys (f k)).trace_inj ?_)
    rw [SetSystem.trace_res, SetSystem.trace_res]
    funext Δ'' θ
    exact congrFun (congrFun (congrFun e Δ'') θ) k
  rfl

/-- **An element over an end of a path comes from an element over the path.** -/
theorem lift [Nonempty K'] {x : EltVal.{u, v} Δ K'} (ht : (Δ.path h).Has t (.el C.pt.1))
    (H : IsElt C (.at h hp) f (t.subst (inst₂ b p)) x) :
    ∃ y, IsElt C (.id _) f t y ∧ y.res (.at h hp) id = x := by
  obtain ⟨m, em, q, hq, rfl⟩ := H
  let m' : World.Hom (Δ.path h) ((Δ.path h).elems C.pt.2) := World.Hom.into C.pt.2 (.id _) (t := t)
    (by rw [show C.pt.1.subst (World.Hom.id (Δ.path h)).sub = C.pt.1 from Exp.subst_var _]
        exact ht)
  have e : m'.comp (.at h hp) = m := World.Hom.ext (by
    rw [em]; funext i; cases i <;> rfl)
  let k₀ : K' := Classical.arbitrary K'
  obtain ⟨z, hz⟩ := (C.sys (f k₀)).res_surj h hp e (q k₀)
  refine ⟨_, ⟨m', rfl, fun k => (C.arrow (f k₀) (f k)).fn z, fun k l => C.arrow_comp _ _ _ _, rfl⟩,
    ?_⟩
  funext Δ'' θ k
  have := (C.sys (f k)).trace_res ((C.arrow (f k₀) (f k)).fn z) (.at h hp) e
  refine (congrFun (congrFun this Δ'') θ).symm.trans ?_
  rw [← (C.arrow _ _).res, hz, hq]

end Path

end IsElt

end Elements

end ComputationalPaths.DependentPath
