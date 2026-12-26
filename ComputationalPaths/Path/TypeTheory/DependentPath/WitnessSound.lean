/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessUniverse
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessNumbers
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessSplit

/-!
# Every derivable judgement respects witnesses

`Derivable.respects`: in a calculus with the triangle rule for pairs, and with one of the two value
rules for extensionality if it has functions, every type and every term respects witnesses in all
worlds.  The calculus may have a universe and natural numbers.  The proof is by induction on
derivations, and the step for each rule is in `WitnessTypes.lean`, `WitnessRules.lean`,
`WitnessTriangle.lean`, `WitnessFunction.lean`, `WitnessUniverse.lean`, `WitnessNumbers.lean` or
`WitnessSplit.lean`.

`NoNewLoopsFunctions.lean` reads off the closed paths and the closed points.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- What the gluing over worlds says about each judgement. -/
def Respects (R : Relations G) : Judgement S → Prop
  | .ctx _ => True
  | .ty Γ A => TyOk R Γ A
  | .tm Γ a A => TmOk R Γ a A

private theorem wit_transport_star {Δ : LiveWorld S R} {B : Ty S} {a b p t : Tm S}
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
  | id _ _ _ iA ia ib => exact TyOk.id iA ia ib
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
  | fnExtRefl hF hE tA tB tf t₁ t₂ _ _ _ i₁ i₂ =>
      exact .of_none rfl (.fnExtRefl hF hE tA tB tf t₁ t₂) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (i₁.is e)) fun e => Is.none.1 (i₂.is e)
  | triangle hT ho tA tB ts tX th t₁ t₂ _ _ _ _ _ i₁ i₂ =>
      exact .of_none rfl (.triangle hT ho tA tB ts tX th t₁ t₂) (fun _ _ _ => rfl)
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
  | fnExtEta hF hE hE' tA tB tf tf' tp tv _ _ _ _ ip _ =>
      exact .of_none rfl (.fnExtEta hF hE hE' tA tB tf tf' tp tv) (fun _ _ _ => rfl)
        (fun _ => rfl) fun e => Is.none.1 (ip.is e)
  | fnExtTriangle hF hE hE' hT tA tB tf tf' tp ta t₁ t₂ _ _ _ _ _ _ i₁ i₂ =>
      exact .of_none rfl (.fnExtTriangle hF hE hE' hT tA tB tf tf' tp ta t₁ t₂) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (i₁.is e)) fun e => Is.none.1 (i₂.is e)
  | fnExtReflTriangle hF hE hR hT tA tB tf ta t₁ t₂ _ _ _ _ i₁ i₂ =>
      exact .of_none rfl (.fnExtReflTriangle hF hE hR hT tA tB tf ta t₁ t₂) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (i₁.is e)) fun e => Is.none.1 (i₂.is e)
  | univ => exact TyOk.univ
  | el _ _ ia => exact TyOk.el ia
  | code hU hc tA iA => exact .code hU hc iA tA
  | pack hU hc tA ta iA ia => exact .pack hU hc iA tA ia ta
  | unpack hU hc tA _ iA ix => exact .unpack hU hc iA tA ix
  | unpackPack hU hc tA ta iA ia =>
      exact .of_hasCode hc iA (fun _ _ _ => rfl) (.unpackPack hU hc tA ta)
        (.unpack hU hc iA tA (.pack hU hc iA tA ia ta)) ia
  | packUnpack hU hc tA tx _ ix =>
      exact .of_none rfl (.packUnpack hU hc tA tx) (fun _ _ _ => rfl) (fun _ => rfl)
        fun e => Is.none.1 (ix.is e)
  | codeTriangle hU hT hc tA tx t₁ t₂ _ _ i₁ i₂ =>
      exact .of_none rfl (.codeTriangle hU hT hc tA tx t₁ t₂) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (i₁.is e)) fun e => Is.none.1 (i₂.is e)
  | ua hU hF ta tb tf tg th th' ia ib ih ig =>
      exact .ua ⟨hU, hF, ia, ta, ib, tb, ih, tf, ig, tg, th, th'⟩
  | uaBeta hU hF ta tb tf tg th th' tx ia _ ih _ _ _ ix =>
      exact .of_none rfl (.uaBeta hU hF ta tb tf tg th th' tx) (fun _ _ _ => rfl)
        (fun e => wit_transport_star (Is.none.1 (ix.is e)))
        fun e => Is.none.1 ((TmOk.app (TyOk.el ia) ih tf ix tx).is e)
  | isSet hT hc tA tp tq _ ip iq =>
      exact .of_none rfl (.isSet hT hc tA tp tq) (fun _ _ _ => rfl)
        (fun e => Is.none.1 (ip.is e)) fun e => Is.none.1 (iq.is e)
  | nat => exact TyOk.nat
  | zero hN => exact .zero hN
  | succ hN _ ih => exact .succ hN ih
  | natRec hN tC tz ts tn iC iz is i => exact .natRec ⟨hN, iC, tC, iz, tz, is, ts⟩ i tn
  | zeroBeta hN tC tz ts iC iz is => exact .zeroBeta ⟨hN, iC, tC, iz, tz, is, ts⟩
  | succBeta hN tC tz ts tn iC iz is i => exact .succBeta ⟨hN, iC, tC, iz, tz, is, ts⟩ i tn
  | split hP tA tB tC tc ts iA iB iC ic is =>
      have M := witnessPairRules R hS.triangle
      have hA : TyGood R _ _ := ⟨tA, iA⟩
      have hB : TyGood R _ _ := ⟨tB, iB⟩
      have hC : TyGood R _ _ := ⟨tC, iC⟩
      exact .split hP hS.triangle hA hB hC ⟨tc, (M.ty_atPair hA hB hC).2, ic⟩
        ⟨ts, (M.ty_sig hA hB).2, is⟩
  | splitBeta hP tA tB tC tc ta tb iA iB iC ic ia ib =>
      have M := witnessPairRules R hS.triangle
      have hA : TyGood R _ _ := ⟨tA, iA⟩
      have hB : TyGood R _ _ := ⟨tB, iB⟩
      have hC : TyGood R _ _ := ⟨tC, iC⟩
      have ha : TmGood R _ _ _ := ⟨ta, iA, ia⟩
      exact .splitBeta hP hS.triangle hA hB hC ⟨tc, (M.ty_atPair hA hB hC).2, ic⟩ ha
        ⟨tb, iB.subst (.inst iA ia ta), ib⟩

end ComputationalPaths.DependentPath
