/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundPaths

/-!
# The value rule for extensionality, and the triangle rule for codes

* `ev_valueAt`: the value at an argument of the path that extensionality gives, with the path to
  the given one.
* `ev_unpackEta`: the same for the path below `unpack`, for the triangle rule for codes.
* `Ev.small`: in an interpretation the types with a code have small fibres.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

theorem Fm.small_path {X : Fm.{u + 1} K} (h : X.toPre.IsSmall) (a b : Sec X.toPre) :
    (X.path a b).toPre.IsSmall := fun x => by
  have := h (x ∘ pr)
  exact small_of_injective.{u} (f := fun p : (X.path a b).fam x => p.1) fun _ _ => Subtype.ext

theorem Fm.small_sig {X : Fm.{u + 1} K} (h : X.toPre.IsSmall) {Y : Fam X.toPre}
    (hY : ∀ {L : St} (x : L → K) (u : X.fam x), (Y.at' x u).toPre.IsSmall) :
    (X.sig Y).toPre.IsSmall := fun x => by
  have := h x
  have := fun u => hY x u id
  exact small_sigma.{u} _

theorem Fm.small_pi {X : Fm.{u + 1} K} (h : X.toPre.IsSmall) {Y : Fam X.toPre}
    (hY : ∀ {L : St} (x : L → K) (u : X.fam x), (Y.at' x u).toPre.IsSmall) :
    (X.pi Y).toPre.IsSmall := fun {L} x => by
  have := fun {L : St} (x : L → K) => h x
  have := fun {L : St} (x : L → K) (u : X.fam x) => hY x u id
  have (M : St) (f : M → L) : Small.{u} ((u : X.fam (x ∘ f)) → (Y.at' (x ∘ f) u).fam id) :=
    small_Pi.{u} _
  have (M : St) : Small.{u} ((f : M → L) → (u : X.fam (x ∘ f)) → (Y.at' (x ∘ f) u).fam id) :=
    small_Pi.{u} _
  have : Small.{u} ((M : St) → (f : M → L) → (u : X.fam (x ∘ f)) → (Y.at' (x ∘ f) u).fam id) :=
    small_Pi.{u} _
  refine small_of_injective.{u} (f := fun (φ : (X.pi Y).fam x) (M : St) (f : M → L) u => φ.1 f u) ?_
  intro φ ψ e
  refine Subtype.ext ?_
  funext M f u
  exact congrFun (congrFun (congrFun e M) f) u

theorem Ev.small {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {v : Val K k} (h : Ev I ρ t v) :
    t.IsSmall → (match k, v with
      | .ty, X => X.fm.toPre.IsSmall
      | .tm, _ => True) := by
  induction h with
  | base => exact fun _ {L} x => inferInstanceAs (Small.{v} (ULift.{v + 1, v} _))
  | fam => exact fun _ {L} x => inferInstanceAs (Small.{v} PUnit.{v + 2})
  | sig _ _ iA iB => exact fun h => Fm.small_sig (iA h.1) fun f u => iB f u h.2
  | pi _ _ iA iB => exact fun h => Fm.small_pi (iA h.1) fun f u => iB f u h.2
  | id _ _ _ iA => exact fun h => Fm.small_path (iA h) _ _
  | univ => exact fun h => h.elim
  | el => exact fun _ {L} x => inferInstanceAs (Small.{v} (ULift.{v + 1, v} _))
  | nat => exact fun _ {L} x => inferInstanceAs (Small.{v} (ULift.{v + 1} Nat))
  | _ => exact fun _ => trivial

theorem EvT.small {ρ : Env.{v + 1} K} {A : Exp S .ty} {X : T K} (h : EvT I ρ A X) (hA : A.IsSmall) :
    X.fm.toPre.IsSmall := Ev.small h hA

section
variable {ρ : Env.{v + 1} K} {X : T.{v + 1} K} {Y : TFam X} {B : Exp S .ty}

/-- **The value rule for extensionality.** -/
theorem ev_valueAt {f f' p a : Tm S} {φ ψ : Sec (X.pi Y).fm.toPre} {x : Sec X.fm.toPre}
    {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (hB : EvT I ρ (B.subst (inst a)) (Y.at' id (x.val id))) (ha : EvM I ρ a ⟨X, x⟩)
    (hf : EvM I ρ f ⟨_, φ⟩) (hp : EvM I ρ p ⟨_, sext η⟩) :
    ∃ (c d : Sec (Y.at' id (x.val id)).fm.toPre)
        (q r : Sec ((Y.at' id (x.val id)).path c d).fm.toPre),
      sapp φ x = ⟨_, c⟩ ∧ sapp ψ x = ⟨_, d⟩ ∧ sapp η x = ⟨_, q⟩ ∧
      EvM I ρ (Tm.valueAt B f f' p a) ⟨_, r⟩ ∧
      (unm q).ty = ((Y.at' id (x.val id)).path c d).path r q := by
  refine ⟨_, _, (sapp η x).el, ?_⟩
  obtain ⟨r, hr⟩ := str_path (Y := Y.at' id (x.val id)) (sapp η x).el
  refine ⟨r, rfl, rfl, rfl, ?_, unm_ty _ hr⟩
  refine EvM.cast (ev_map hB hf hp (sapp η x).el ?_) hr
  refine EvM.cast (.app (X := X.sub pr) (Y := Y.sub pr) (φ := line (X := (X.pi Y).fm) (sext η))
    (a' := x.sub pr) .var (Ev.wk₂ (k := .tm) ha)) ?_
  have e : Y.at' pr (x.val pr) = (Y.at' id (x.val id)).sub pr :=
    (congrArg (Y.at' pr) (x.res pr id)).symm.trans (Y.nat pr id (x.val id))
  refine Dv.ext' e ?_
  refine (heq_of_eq ((Y.at' pr (x.val pr)).fm.res_id (x := id) _)).trans ?_
  exact Fm.res_heq (congrArg T.fm e) (gr₀ (gr₀ id))
    (eE_res η id (x.val id) pr (x.val pr) (x.res pr id).symm)

/-- The path below `unpack`. -/
theorem ev_unpackEta {A : Exp S .ty} {x : Tm S} (hA : EvT I ρ A X) (h : X.fm.toPre.IsSmall)
    {x' : Sec (T.elt (X.fm.shrink h)).fm.toPre} (hx : EvM I ρ x ⟨_, x'⟩)
    (hp : EvM I ρ (.packUnpack A x) ⟨_, kon x'⟩) :
    ∃ r : Sec (X.path (sunpack h x') (sunpack h x')).fm.toPre,
      EvM I ρ (Tm.unpackEta A x) ⟨_, r⟩ ∧
      (unm (kon (sunpack h x'))).ty = (X.path _ _).path r (kon (sunpack h x')) := by
  obtain ⟨r, hr⟩ := str_path (kon (sunpack h x'))
  refine ⟨r, EvM.cast (ev_map hA ?_ hp (kon (sunpack h x')) ?_) hr, unm_ty _ hr⟩
  · exact EvM.cast (.pack h (.unpack h hA hx)) (congrArg (Dv.mk _) (spack_sunpack h x'))
  · refine EvM.cast (.unpack (x' := line (X := (T.elt (X.fm.shrink h)).fm) (kon x')) (h.sub pr)
      hA.wk₂ .var) ?_
    exact congrArg (Dv.mk (X.sub pr)) ((congrArg (sunpack (h.sub pr))
      (line_const (X := (T.elt (X.fm.shrink h)).fm) x')).trans
        (line_const (X := X.fm) (sunpack h x')).symm)
end

end ComputationalPaths.DependentPath.Corner
