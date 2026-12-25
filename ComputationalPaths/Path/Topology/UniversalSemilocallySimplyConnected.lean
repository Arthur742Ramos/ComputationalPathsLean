/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.EndpointAbsorption
import ComputationalPaths.Path.Topology.EndpointVaryingLadder
import ComputationalPaths.Path.Topology.UniversalQuotientTransfer
import ComputationalPaths.Path.Topology.UniversalGlobalBasedFiber

/-!
# The universal path-class quotient on semilocally simply connected spaces

On a locally path connected, semilocally simply connected space, the projection
from the compact-open path space to path classes is open. The endpoint-varying
ladder and endpoint absorption give the proof. Consequently composition on the
universal scoped quotient is continuous for the ordinary pair topology, and its
based fibers are homeomorphic to the ordinary loop quotients.
-/

namespace ComputationalPaths.Path.GeometricTopology.QuotientFundamentalGroup

open Set Topology
open scoped ContinuousMap Topology unitInterval

private theorem homotopic_of_ladder_reverse
    {X : Type*} [TopologicalSpace X]
    {a b a' b' : X}
    (eta : _root_.Path a b) (delta : _root_.Path a' b')
    (beta0 : _root_.Path a a') (beta1 : _root_.Path b b')
    (h : eta.Homotopic (beta0.trans (delta.trans beta1.symm))) :
    delta.Homotopic (beta0.symm.trans (eta.trans beta1)) := by
  let e := _root_.Path.Homotopic.Quotient.mk eta
  let d := _root_.Path.Homotopic.Quotient.mk delta
  let c0 := _root_.Path.Homotopic.Quotient.mk beta0
  let c1 := _root_.Path.Homotopic.Quotient.mk beta1
  have hq : e = c0.trans (d.trans c1.symm) := by
    have hmk := _root_.Path.Homotopic.Quotient.eq.mpr h
    simpa only [e, d, c0, c1,
      _root_.Path.Homotopic.Quotient.mk_trans,
      _root_.Path.Homotopic.Quotient.mk_symm] using hmk
  have hq' := _root_.congrArg
    (fun z : _root_.Path.Homotopic.Quotient a b =>
      _root_.Path.Homotopic.Quotient.trans
        (_root_.Path.Homotopic.Quotient.symm c0)
        (_root_.Path.Homotopic.Quotient.trans z c1)) hq
  simp only [_root_.Path.Homotopic.Quotient.trans_assoc,
    _root_.Path.Homotopic.Quotient.symm_trans,
    _root_.Path.Homotopic.Quotient.trans_refl] at hq'
  have hleft : c0.symm.trans (c0.trans d) = d := by
    rw [← _root_.Path.Homotopic.Quotient.trans_assoc,
      _root_.Path.Homotopic.Quotient.symm_trans,
      _root_.Path.Homotopic.Quotient.refl_trans]
  rw [hleft] at hq'
  exact _root_.Path.Homotopic.Quotient.eq.mp
    (by simpa [e, d, c0, c1] using hq'.symm)

end ComputationalPaths.Path.GeometricTopology.QuotientFundamentalGroup

namespace ComputationalPaths.Path.GeometricTopology.ScopedGeometricRewrite

open scoped ContinuousMap Topology unitInterval
open QuotientFundamentalGroup

private theorem projection_eq_iff_varying_homotopic
    {A : Type*} [TopologicalSpace A]
    (gamma delta : C(I, A)) :
    universalPathClassProjection (A := A) gamma =
      universalPathClassProjection (A := A) delta ↔
      ∃ (hsrc : gamma 0 = delta 0) (htgt : gamma 1 = delta 1),
        (pathOfContinuousMap gamma).Homotopic
          ((pathOfContinuousMap delta).cast hsrc htgt) := by
  constructor
  · intro h
    have hcode :
        (⟨gamma 0, gamma 1,
          _root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap gamma)⟩ :
            FundamentalArrowCode A) =
          ⟨delta 0, delta 1,
            _root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap delta)⟩ := by
      rw [← universalPathClassProjection_code (pathOfContinuousMap gamma),
        ← universalPathClassProjection_code (pathOfContinuousMap delta)]
      exact _root_.congrArg (fun c : ScopedClass
        (universalPresentation (A := A)) =>
        (universalRealizedFundamentalArrowHomeomorph (A := A) c).val) h
    have hsrc : gamma 0 = delta 0 :=
      _root_.congrArg (fun c : FundamentalArrowCode A => c.1) hcode
    have htgt : gamma 1 = delta 1 :=
      _root_.congrArg (fun c : FundamentalArrowCode A => c.2.1) hcode
    have hcast :
        (⟨delta 0, delta 1,
          _root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap delta)⟩ :
            FundamentalArrowCode A) =
          ⟨gamma 0, gamma 1,
            (_root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap delta)).cast
              hsrc htgt⟩ := by
      simpa using fundamentalArrowCode_cast hsrc.symm htgt.symm
        (_root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap delta))
    have hcode' := hcode.trans hcast
    have hrest :
        (⟨gamma 1,
          _root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap gamma)⟩ :
          Σ y : A, _root_.Path.Homotopic.Quotient (gamma 0) y) =
        ⟨gamma 1,
          (_root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap delta)).cast
            hsrc htgt⟩ := by
      exact eq_of_heq (Sigma.ext_iff.mp hcode').2
    have hq : _root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap gamma) =
        (_root_.Path.Homotopic.Quotient.mk (pathOfContinuousMap delta)).cast
          hsrc htgt := by
      exact eq_of_heq (Sigma.ext_iff.mp hrest).2
    rw [← _root_.Path.Homotopic.Quotient.mk_cast] at hq
    exact ⟨hsrc, htgt, Quotient.exact hq⟩
  · rintro ⟨hsrc, htgt, hhom⟩
    have hcm : ((pathOfContinuousMap delta).cast hsrc htgt).toContinuousMap =
        delta := by
      ext t
      rfl
    have hpath := (universalPathClassProjection_eq_iff_homotopic
      (pathOfContinuousMap gamma)
      ((pathOfContinuousMap delta).cast hsrc htgt)).2 hhom
    rw [hcm] at hpath
    change universalPathClassProjection (A := A) gamma =
      universalPathClassProjection (A := A) delta at hpath
    exact hpath

/-- The universal path-class projection is open on locally path-connected,
semilocally simply connected spaces. -/
theorem universalPathClassProjection_isOpenMap_of_semilocallySimplyConnected
    {A : Type*} [TopologicalSpace A] [LocallyPathConnectedSpace A]
    (hsemi : QuotientFundamentalGroup.SemilocallySimplyConnected A) :
    IsOpenMap (universalPathClassProjection (A := A)) := by
  intro W hW
  apply (universalPathClassProjection_isQuotient (A := A)).isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro delta hdelta
  obtain ⟨eta, heta, hproj⟩ := hdelta
  obtain ⟨hsrc, htgt, hhom⟩ :=
    (projection_eq_iff_varying_homotopic eta delta).mp hproj
  let etaP := pathOfContinuousMap eta
  let deltaP := (pathOfContinuousMap delta).cast hsrc htgt
  have hdeltaCM : deltaP.toContinuousMap = delta := by
    ext t
    rfl
  obtain ⟨U0, U1, hU0open, haU0, hU1open, hbU1, habsorb⟩ :=
    exists_endpoint_absorption etaP hW heta
  obtain ⟨N, hNopen, hdeltaN, hLadder⟩ :=
    exists_endpoint_varying_ladder hsemi deltaP
      hU0open haU0 hU1open hbU1
  refine ⟨N, ?_, hNopen, ?_⟩
  · intro zeta hzeta
    obtain ⟨beta0, beta1, hbeta0, hbeta1, hL⟩ := hLadder zeta hzeta
    have hreverse := QuotientFundamentalGroup.homotopic_of_ladder_reverse
      deltaP (pathOfContinuousMap zeta) beta0 beta1 hL
    have hmiddle : (deltaP.trans beta1).Homotopic
        (etaP.trans beta1) :=
      _root_.Path.Homotopic.hcomp hhom.symm (_root_.Path.Homotopic.refl beta1)
    have hfull : (beta0.symm.trans (deltaP.trans beta1)).Homotopic
        (beta0.symm.trans (etaP.trans beta1)) :=
      _root_.Path.Homotopic.hcomp (_root_.Path.Homotopic.refl beta0.symm) hmiddle
    have hzetaHom := hreverse.trans hfull
    have hbeta0symm : Set.range beta0.symm ⊆ U0 := by
      rw [_root_.Path.symm_range]
      exact hbeta0
    obtain ⟨omega, homega, homegaHom⟩ :=
      habsorb beta0.symm beta1 hbeta0symm hbeta1
    have hpathHom : (pathOfContinuousMap zeta).Homotopic omega :=
      hzetaHom.trans homegaHom.symm
    have hprojEq := (universalPathClassProjection_eq_iff_homotopic
      (pathOfContinuousMap zeta) omega).2 hpathHom
    refine ⟨omega.toContinuousMap, homega, ?_⟩
    change universalPathClassProjection (A := A) zeta =
      universalPathClassProjection (A := A) omega.toContinuousMap at hprojEq
    exact hprojEq.symm
  · simpa [hdeltaCM] using hdeltaN

theorem universalProductCompatibility_of_semilocallySimplyConnected
    {A : Type*} [TopologicalSpace A] [LocallyPathConnectedSpace A]
    (hsemi : QuotientFundamentalGroup.SemilocallySimplyConnected A) :
    ProductQuotientCompatibility (universalPresentation (A := A)) :=
  universalProductCompatibility_of_open_path_projection
    (universalPathClassProjection_isOpenMap_of_semilocallySimplyConnected hsemi)

theorem continuous_universalComposition_of_semilocallySimplyConnected
    {A : Type*} [TopologicalSpace A] [LocallyPathConnectedSpace A]
    (hsemi : QuotientFundamentalGroup.SemilocallySimplyConnected A) :
    Continuous (scopedCompositionOnProduct (universalPresentation (A := A)) :
      ScopedComposablePair (universalPresentation (A := A)) →
        ScopedClass (universalPresentation (A := A))) :=
  continuous_universalComposition_of_open_path_projection
    (universalPathClassProjection_isOpenMap_of_semilocallySimplyConnected hsemi)

/-- For a locally path-connected and semilocally simply connected space, the loop quotient is
homeomorphic to the classes that start and end at `x`. -/
noncomputable def universalBasedFiberHomeomorph_of_semilocallySimplyConnected
    {A : Type*} [TopologicalSpace A] [LocallyPathConnectedSpace A]
    (hsemi : QuotientFundamentalGroup.SemilocallySimplyConnected A) (x : A) :
    QuotientFundamentalGroup.LoopQuot A x ≃ₜ universalBasedArrowSet x :=
  basedGlobalFiberHomeomorph x
    (universalPathClassProjection_isOpenMap_of_semilocallySimplyConnected hsemi)

end ComputationalPaths.Path.GeometricTopology.ScopedGeometricRewrite
