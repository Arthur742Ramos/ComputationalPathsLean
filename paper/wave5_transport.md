# Wave 5: Transport Rules

> **Corrected, December 2026.** The first version (February 2026) concluded that the transport and
> groupoid rules have no critical pairs, that the two systems are orthogonal, and that syntactic
> confluence of the combination needs UIP. None of this is established. The file it went with,
> `Path/Rewrite/TransportConfluence.lean`, has been removed.

## Two rewrite systems

- **The completed groupoid rules** `CStep` rewrite abstract expressions `Expr` (`atom`, `refl`,
  `symm`, `trans`). They are confluent and terminating (`GroupoidConfluence.lean`).
- **The transport rules** are constructors of `Path.Step`, which rewrites paths
  (`Path/Rewrite/Step.lean`):
  `transport_refl_beta`, `transport_trans_beta`, `transport_symm_left_beta`,
  `transport_symm_right_beta`, `transport_sigmaMk_fst_beta`, `transport_sigmaMk_dep_beta` and
  `subst_sigmaMk_dep_beta`.

So no transport rule is a rule of `CStep`. This says nothing about `Path.Step`, which has both the
groupoid rules and the transport rules: there `symm`, `trans` and the type-former operations are
functions on paths, so two rules can apply to one path without their patterns looking alike
(`Path/Rewrite/StepClassification.lean` gives examples). The overlaps of the transport rules with
the other rules have not been analysed.

## What holds for `Path.Step`

- Confluence holds on raw paths (`ConfluenceProof.hasConfluenceProp`), because `Rw` relates any two
  parallel paths. It needs no assumption about UIP, and it is no evidence about particular overlaps.
- Termination fails wherever there is a path (`QuotientPathInduction.step_not_wellFounded`).
- Each step preserves the underlying equality (`step_toEq`).
