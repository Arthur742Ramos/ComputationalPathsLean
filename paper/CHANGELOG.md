# Changelog

- Synced the RwEq and RwEqProp definitions with the Type-valued RwEq/Nonempty wrapper used in the Lean codebase.
- Added rewriting/confluence citations for type-valued closures (RwT/ARTC), Sigma-witnessed Church-Rosser, and deep rewriting combinators (Conversion, NormalFormWitness).
- Added coherence citations for pentagon and Eckmann-Hilton proofs, and noted the OmegaWeakGroupoid packaging with coherences stated after rweq_toEq truncation.
- Added an applications paragraph for deep deformation theory (formal deformations, equivalence, obstruction/unobstructedness, rigidity) with Type-valued RwEq.

Modules cited:
- ComputationalPaths/Path/Rewrite/ConfluenceDeepType.lean
- ComputationalPaths/Path/Rewrite/RewritingDeep.lean
- ComputationalPaths/Path/OmegaGroupoid/PentagonProof.lean
- ComputationalPaths/Path/OmegaGroupoid/EckmannHiltonProof.lean
- ComputationalPaths/Path/OmegaGroupoid/OmegaWeakGroupoid.lean
- ComputationalPaths/Path/Algebra/DeformationDeep.lean (since removed; see DeformationTheory.lean and DeformationTheoryDeep.lean)
