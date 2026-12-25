/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessFunction

/-!
# Every derivable judgement respects witnesses

`Derivable.respects`: in a calculus with the triangle rule for pairs, with the value rule for
extensionality if it has functions, and without a universe, every type and every term
respects witnesses in all worlds.  The proof is by induction on derivations, and the step for
each rule is in `WitnessTypes.lean`, `WitnessRules.lean`, `WitnessTriangle.lean` or
`WitnessFunction.lean`.

`NoNewLoopsFunctions.lean` reads off the closed paths and the closed points.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- What the gluing over worlds says about each judgement. -/
def Respects (R : Relations G) : Judgement S → Prop
  | .ctx _ => True
  | .ty Γ A => TyOk R Γ A
  | .tm Γ a A => TmOk R Γ a A

private theorem wit_transport_star {Δ : World S R} {B : Ty S} {a b p t : Tm S}
    {σ : Nat → Tm S} {w : Nat → W Δ} (h : wit t Δ σ w = .star) :
    wit (Tm.transport B a b p t) Δ σ w = .star := by
  change witJ Δ _ _ _ _ _ (wit t Δ σ w) = _
  rw [h, witJ, bwd, trI_star, tr_star]

/-- **Every derivable judgement respects witnesses.** -/
theorem Derivable.respects (hS : S.Coherent) {j : Judgement S} (h : Derivable R j) :
    Respects R j := by
  induction h with
  | nil => trivial
  | cons => trivial
  | base => exact TyOk.base
  | fam _ ta => exact TyOk.fam ta
  | sig _ _ iA iB => exact TyOk.sig iA iB
  | id _ _ _ _ ia ib => exact TyOk.id ia ib
  | var _ l => exact .var l
  | vertex v => exact .vertex v
  | point x => exact .given x
  | edge e => exact .quote (.edge e)
  | @rel Γ v w p q hΓ hr =>
      exact .of_none rfl (.rel hΓ hr) (fun _ _ _ => rfl) (fun _ => wit_quote p _ _)
        fun _ => wit_quote q _ _
  | over hΓ hx =>
      exact .of_none rfl (.over hΓ hx) (fun _ _ _ => rfl) (fun _ => wit_transport_star rfl)
        fun _ => rfl
  | pair _ tB ta tb iA iB ia ib => exact .pair ⟨iA, iB, tB, ia, ta, ib, tb⟩
  | fst _ _ _ _ _ is => exact TmOk.fst is
  | snd tA tB ts iA _ is => exact TmOk.snd is iA (.fst tA tB ts)
  | refl _ ta _ ia => exact .refl ia ta
  | J _ ta _ tp tC td iA ia ib ip iC id => exact .J ⟨iA, ia, ta, ib, ip, tp, iC, tC, id, td⟩
  | fstBeta _ tB ta tb iA iB ia ib => exact .fstBeta ⟨iA, iB, tB, ia, ta, ib, tb⟩
  | sndBeta _ tB ta tb iA iB ia ib => exact .sndBeta ⟨iA, iB, tB, ia, ta, ib, tb⟩
  | pairEta tA tB ts iA iB is => exact .pairEta hS.triangle iA tA iB tB is ts
  | jBeta tA ta tC td iA ia iC id =>
      exact .jBeta ⟨iA, ia, ta, ia, .refl ia ta, .refl tA ta, iC, tC, id, td⟩
  | triangle hT tA tB ts tX th t₁ t₂ _ _ _ _ _ i₁ i₂ =>
      exact .of_none rfl (.triangle hT tA tB ts tX th t₁ t₂) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (i₁.is e)) fun e => Is.none.1 (i₂.is e)
  | pi _ _ _ iA iB => exact TyOk.pi iA iB
  | lam hF tA tB tb iA iB ib => exact .lam ⟨hF, iA, tA, iB, tB, ib, tb⟩
  | app _ _ _ tf ta iA _ ih ia => exact .app iA ih tf ia ta
  | lamBeta hF tA tB tb ta iA iB ib ia => exact .lamBeta ⟨hF, iA, tA, iB, tB, ib, tb⟩ ia ta
  | fnExt hF tA tB tf tf' th iA iB ih ih' i =>
      exact .fnExt ⟨hF, hS.extBeta hF, iA, tA, iB, tB, ih, tf, ih', tf', i, th⟩
  | fnExtBeta hF hE tA tB tf tf' th ta t₁ t₂ _ _ _ _ _ _ i₁ i₂ =>
      exact .of_none rfl (.fnExtBeta hF hE tA tB tf tf' th ta t₁ t₂) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (i₁.is e)) fun e => Is.none.1 (i₂.is e)
  | univ hU => exact absurd hU hS.noUniverse
  | el hU => exact absurd hU hS.noUniverse
  | code hU => exact absurd hU hS.noUniverse
  | pack hU => exact absurd hU hS.noUniverse
  | unpack hU => exact absurd hU hS.noUniverse
  | unpackPack hU => exact absurd hU hS.noUniverse
  | packUnpack hU => exact absurd hU hS.noUniverse
  | ua hU => exact absurd hU hS.noUniverse
  | uaBeta hU => exact absurd hU hS.noUniverse

end ComputationalPaths.DependentPath
