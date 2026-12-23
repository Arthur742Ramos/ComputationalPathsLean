# Changelog

December 2026, corrections against the Lean code in `main`:

- `main.tex`: the bicategory of paths is strict; the derivation tower is contractible from dimension 2 and stops at dimension 5; the weak ω-groupoid theorem in all dimensions is about the native tower; the free groupoid theorem is about expressions and presented paths; Seifert-van Kampen is stated for one-vertex presentations; univalence fails; the critical pairs are the 48 families of `CPFamily`; the diamond property is no longer claimed.
- `svk/main.tex`: exactness of the low-degree fibration sequence, the genus-two group, the higher cells, coverings and Mayer-Vietoris are described as they now stand. The counts still describe version 0.4.2.
- Neither copy held by a journal changes. `svk/response_to_reviewer.tex` is left as it was sent.

Earlier:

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
