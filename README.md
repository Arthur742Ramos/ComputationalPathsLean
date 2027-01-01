# ComputationalPathsLean

[![CI](https://github.com/Arthur742Ramos/ComputationalPathsLean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Arthur742Ramos/ComputationalPathsLean/actions/workflows/lean_action_ci.yml)
[![Palomar Readiness](https://github.com/Arthur742Ramos/ComputationalPathsLean/actions/workflows/palomar-readiness.yml/badge.svg)](https://github.com/Arthur742Ramos/ComputationalPathsLean/actions/workflows/palomar-readiness.yml)
[![Lean](https://img.shields.io/badge/Lean-4.37.1-orange)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.1-blue)](https://github.com/leanprover-community/mathlib4)

A Lean 4 library about **computational paths**: equality proofs that keep a record of the
rewrite steps behind them. It accompanies the book *Computational Paths: The Calculus of
Equality* (College Publications, 2026) and several papers.

```lean
structure Path {A : Type u} (a b : A) where
  steps : List (Step A)
  proof : a = b
```

On these paths the library defines a rewrite relation `Step` with 77 rules, its closure
`RwEq`, and the quotient `PathRwQuot`. It then asks what the recorded steps can and cannot
tell us, and builds calculi in which different loops stay different.

## Start here

- [Getting started](docs/GETTING_STARTED.md): choose an import, run examples, and understand
  the distinction between raw, presented, typed, and geometric paths.
- [Main results index](docs/MAIN_RESULTS.md): the generated, checked registry with
  declaration links and exact transitive axiom sets. See also the [overview](#main-results).
- [API documentation](docs/API_DOCS.md): instructions for generating and serving the HTML
  reference locally; the source index is available directly in this repository.
- [What is not claimed](#what-is-not-claimed) and [errata](ERRATA.md): the limits of the models.
- [Architecture](docs/ARCHITECTURE.md) and [axiom inventory](docs/axioms.md): how the library
  is organized and checked.
- [Release checklist](docs/RELEASE_CHECKLIST.md): pinned builds, current tag status,
  and reproducible release checks.

## Main results

[`ComputationalPaths/MainResults.lean`](ComputationalPaths/MainResults.lean) lists the
registered results with their exact transitive axiom sets, and the build checks them.
The [generated index](docs/MAIN_RESULTS.md) is the complete registered list; the tables
below are a mathematical overview. The library
contains no `sorry` and declares no axioms. Its results use at most Lean's own three:
`propext`, `Quot.sound` and `Classical.choice`.

**The rewrite quotient is ambient equality.** `RwEq` relates any two paths with the same
ends. This comes from the rules for functions: the groupoid rules alone do not do it.

| Result | Lean name |
|---|---|
| Any two parallel paths are rewrite equivalent | [`rweqAny`](ComputationalPaths/Path/Rewrite/TraceCollapse.lean) |
| `PathRwQuot A a b ≃ PLift (a = b)`, for every type `A` | [`pathRwQuotEquivPLiftEq`](ComputationalPaths/Path/TypeTheory/QuotientPathInduction.lean) |
| The groupoid rules alone keep some parallel paths apart | [`groupoid_fragment_not_total`](ComputationalPaths/Path/TypeTheory/QuotientPathInduction.lean) |
| Equality with extra data has unrestricted path induction exactly when the data over reflexivity is contractible | [`metadata_fiber_criterion`](ComputationalPaths/Path/TypeTheory/MetadataJ.lean) |

**Rewriting on path expressions.** Expressions are syntax, so here rewriting does tell them
apart. The system has the eight groupoid rules and two cancellation rules.

| Result | Lean name |
|---|---|
| The system terminates | [`cstep_termination`](ComputationalPaths/Path/Rewrite/GroupoidConfluence.lean) |
| The system is confluent | [`confluence`](ComputationalPaths/Path/Rewrite/GroupoidConfluence.lean) |
| Without the two cancellation rules it is not | [`step_not_locally_confluent`](ComputationalPaths/Path/Rewrite/NewmanLemma.lean) |

**Fundamental groups of presented spaces.** A space is given by generating loops and
relators, and its loops are taken up to the groupoid laws and the relators.

| Result | Lean name |
|---|---|
| Circle: `ℤ` | [`CirclePresented.OneGenerator.piOneGroupEquivInt`](ComputationalPaths/Path/CompPath/CirclePresented.lean) |
| Torus: `ℤ × ℤ` | [`TorusPresented.piOneGroupEquivIntProd`](ComputationalPaths/Path/CompPath/TorusPresented.lean) |
| Klein bottle: `ℤ ⋊ ℤ` | [`KleinBottlePresented.piOneGroupEquiv`](ComputationalPaths/Path/CompPath/KleinBottleStep.lean) |
| Real projective space of dimension at least 2: two elements | [`rpnPiOneEquivZ2`](ComputationalPaths/Path/CompPath/RealProjective.lean) |
| Seifert–van Kampen, for presentations with one vertex | [`presentedSeifertVanKampenEquiv`](ComputationalPaths/Path/CompPath/PresentedSeifertVanKampen.lean) |
| Figure-eight: the free product of two copies of `ℤ` | [`figureEightPresentedPiOneEquiv`](ComputationalPaths/Path/CompPath/PresentedSeifertVanKampen.lean) |
| The figure-eight group is not commutative | [`figureEightPresented_noncommutative`](ComputationalPaths/Path/CompPath/PresentedSeifertVanKampen.lean) |
| The genus-2 surface group is not commutative | [`Genus2Surface.loop_a₁_b₁_not_commute`](ComputationalPaths/Path/CompPath/SeifertVanKampenDerived.lean) |
| The geometric realization of a presented groupoid has that groupoid as its fundamental groupoid | [`topologicalFundamentalGroupoidEquivalence`](ComputationalPaths/Path/Homotopy/PresentedGroupoidRealization.lean) |

**Paths between paths in a 2-complex.** A 2-complex is a graph with cells, each with two paths as
its sides. A derivation of `p = q` uses groupoid laws and cells. Derivations are taken up to the
laws of a 2-groupoid, and a place is an arrow of the presented groupoid. These results are
classical in topology. No condition on the complex is needed.

| Result | Lean name |
|---|---|
| Two derivations of `p = q` are equal exactly when they use each cell equally often at each place | [`derivEq_iff_uses`](ComputationalPaths/Path/Homotopy/TwoComplex/Exact.lean) |
| A count of cells comes from a derivation of `p = q` exactly when its boundary is the difference of the edge counts of `p` and `q` | [`exists_uses_iff`](ComputationalPaths/Path/Homotopy/TwoComplex/Exact.lean) |
| So the second homotopy group, the derivations of `refl = refl`, is the kernel of the boundary | [`piTwoEquiv`](ComputationalPaths/Path/Homotopy/TwoComplex/Exact.lean) |
| All uses of the groupoid laws between two base paths have the same 2-cell in a bicategory whose arrows have inverses, and equal derivations have equal 2-cells | [`Reading.law_unique`, `Reading.deriv_eq`](ComputationalPaths/Path/Homotopy/TwoComplex/Coherence.lean) |
| A criterion for any two derivations of an equality to be equal: each cell has an edge of its own, met once, or twice with a loop of infinite order between | [`aspherical_of_private`](ComputationalPaths/Path/Homotopy/TwoComplex/Aspherical.lean) |
| In the usual presentation of a compact surface any two derivations of an equality are equal, except for the sphere and the projective plane | [`surface_aspherical_iff`](ComputationalPaths/Path/Homotopy/TwoComplex/Surfaces.lean) |
| For the presentations of the sphere and the projective plane the second homotopy group is `ℤ` | [`spherePiTwo`, `projectivePlanePiTwo`](ComputationalPaths/Path/Homotopy/TwoComplex/Surfaces.lean) |

**Typed paths.** A calculus of path terms with products and functions, over a graph or a
presented groupoid. Its own equality keeps distinct loops distinct.

| Result | Lean name |
|---|---|
| Any two beta-eta computations between the same points are equal | [`PathEq.coherence`](ComputationalPaths/Path/TypeTheory/TypedPath/Coherence.lean) |
| The triangle rule for pairs, which coherence uses, does not follow from the other rules | [`pair_triangle_independent`](ComputationalPaths/Path/TypeTheory/TypedPath/Independence.lean) |
| Neither does the triangle rule for functions | [`lam_triangle_independent`](ComputationalPaths/Path/TypeTheory/TypedPath/Independence.lean) |
| Closed typed paths between vertices are the arrows of the presented groupoid | [`presentedEquivTyped`](ComputationalPaths/Path/TypeTheory/TypedPath/PresentedFull.lean) |
| A description of the path terms in every context and at every type, by normal terms | [`openEquiv`](ComputationalPaths/Path/TypeTheory/TypedPath/Open.lean) |

**Dependent types over typed paths.** Families that vary along the paths of a presented
groupoid, with dependent pairs and, if wanted, dependent functions with extensionality and a
univalent universe. Path induction is a rule of this calculus; the theorem is that it merges no
loops. There is no equality judgment for points: each computation is itself a path. The universe
has codes for families, identity types, and pairs and functions of these, but not for the base type.
The calculus may also have natural numbers, with a code. The rows about paths between paths are for
calculi without them, except where numbers are mentioned.

| Result | Lean name |
|---|---|
| The rules, path induction included, identify no loops: two base paths are connected exactly when they are equal in the presented groupoid | [`connected_quote_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/Conservative.lean) |
| Transport carries a point of a family exactly where the edges carry it | [`transport_connected_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/Conservative.lean) |
| The paths between two pairs come from the base paths that carry one point to the other | [`pair_connected_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/Conservative.lean) |
| Without a triangle rule for pairs there is a closed loop at every vertex that is no base path, because two computations of a projection are not connected | [`etaLoop_not_connected`](ComputationalPaths/Path/TypeTheory/DependentPath/NewLoops.lean) |
| With that rule, and without functions and universe, every closed path between vertices is connected to a base path | [`exists_connected_quote`](ComputationalPaths/Path/TypeTheory/DependentPath/NoNewLoops.lean) |
| So there the closed paths between vertices are exactly the arrows of the presented groupoid | [`presentedEquivClosed`](ComputationalPaths/Path/TypeTheory/DependentPath/NoNewLoops.lean) |
| There every closed point of a family is the transport of a given point along a base path | [`exists_connected_transport`](ComputationalPaths/Path/TypeTheory/DependentPath/FamilyPoints.lean) |
| One given point and no rule for the edges gives the universal cover: its closed points over a vertex are the arrows to that vertex | [`coverEquivClosed`](ComputationalPaths/Path/TypeTheory/DependentPath/FamilyPoints.lean) |
| There is a path between two functions exactly when there is one between their values at a variable | [`connected_pi_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/Functions.lean) |
| Without a rule for the values of the paths that extensionality gives, there is a closed loop at every vertex that is no base path | [`extLoop_not_connected`](ComputationalPaths/Path/TypeTheory/DependentPath/Functions.lean) |
| With that rule functions add no loops, and neither do a universe and natural numbers. So there are no new loops exactly when the calculus has the triangle rule for pairs and, if it has functions, this value rule or the simple one, which says only that extensionality of the trivial family is the trivial path | [`coherent_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/NoNewLoopsFunctions.lean) |
| With natural numbers and a universe, every closed number has a path to a numeral exactly when the calculus has these two rules. This includes numbers that are moved along paths from univalence | [`hasNumerals_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/CanonicalNumbers.lean) |
| Without a universe every closed number has a path to a numeral, and neither rule is needed | [`hasNumerals_of_not_universe`](ComputationalPaths/Path/TypeTheory/DependentPath/NumeralsWithoutUniverse.lean) |
| That the two rules are enough is proved without choice, also with a univalent universe. If the generators can be listed and the options and relations are decidable, typing is decidable, and a function finds the numeral of a closed number and a path to it. It searches through all raw terms, so it always ends but is not practical | [`Families.Coherent.findNumeral`](ComputationalPaths/Path/TypeTheory/DependentPath/FindNumeral.lean), [`Exp.infer_iff_tm`](ComputationalPaths/Path/TypeTheory/DependentPath/TypeChecking.lean) |
| Transport along the path of codes that a path gives is transport in the type itself | [`transport_codePath`](ComputationalPaths/Path/TypeTheory/DependentPath/Universe.lean) |
| The universe has a loop that is not trivial, from the two-point family that the loop of the circle swaps | [`codeLoop_not_refl`](ComputationalPaths/Path/TypeTheory/DependentPath/Universe.lean) |
| With functions the universe has full univalence, with or without the value rule: two paths between codes are connected exactly when their transports are connected at a variable | [`univ_connected_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/Univalence.lean) |
| Without functions and universe, paths between paths are not unique: a relation between a path and itself gives a new one, and its integer powers are all different | [`intEmbedding_injective`](ComputationalPaths/Path/TypeTheory/DependentPath/PathsBetweenPaths.lean) |
| The points of a family can have loops: over the disc, whose closed loops are all trivial, a family with one given point has a different loop at it for each integer | [`disc_family_loops`](ComputationalPaths/Path/TypeTheory/DependentPath/FamilyLoops.lean) |
| An optional rule says that families and the other types with a code are sets. With it paths between paths are unique, no loop is added or identified, and the closed terms describe the presented groupoid completely | [`Families.Coherent.presented_groupoid`](ComputationalPaths/Path/TypeTheory/DependentPath/SetRule.lean) |
| The sphere, one vertex with one relation, has only trivial closed loops and at least one path between paths for each integer | [`sphereWeight_surjective`](ComputationalPaths/Path/TypeTheory/DependentPath/PathsBetweenPaths.lean) |
| Without functions and universe, the calculus keeps apart all derivations over a 2-complex that are not equal, if no two cells have the same sides: each closed path between paths has a derivation, and every derivation occurs | [`TwoPath.toHom₂_surjective`](ComputationalPaths/Path/TypeTheory/DependentPath/DerivationsApart.lean) |
| With the triangle rule for pairs, and without a universe and the rule for sets, the cells generate all closed paths between two base paths. The calculus may have dependent functions with extensionality, if it also has exactly one of the two value rules above and no expansion path next to the first of them | [`exists_connected_derivTerm`](ComputationalPaths/Path/TypeTheory/DependentPath/GeneratedPaths.lean) |
| Without functions, universe and the rule for sets, this holds exactly when the calculus has the triangle rule for pairs, and not a separate one for every term | [`cells_generate_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/NoTriangle.lean) |
| With functions the same is exact too, for calculi without a separate triangle for every term: the cells generate these paths exactly when the calculus has the triangle rule for pairs and, if it has functions, a value rule for extensionality. Here it does not have both value rules, nor the expansion path next to the first of them | [`cells_generate_iff_coherent`](ComputationalPaths/Path/TypeTheory/DependentPath/PlotExact.lean) |
| The triangle rule for pairs says that the eta step of a pair `(a, b)` is the path its two beta steps give. In every calculus of this kind the eta step can be corrected so that it satisfies the rule | [`triangle_iff_pairEta`, `Connected.etaCorrected_triangle`](ComputationalPaths/Path/TypeTheory/DependentPath/EtaCorrected.lean) |
| An optional triangle rule for the universe says that the two ways from `unpack (pack (unpack x))` to `unpack x` agree. It adds no loops, and the step `packUnpack` can be corrected so that it satisfies the rule, in every calculus with a universe | [`codeTriangle_iff_pack`, `Connected.packCorrected_triangle`](ComputationalPaths/Path/TypeTheory/DependentPath/UniverseTriangle.lean) |
| The value rule for extensionality says two things: extensionality of the trivial family is the trivial path, and every family of paths between the values of two functions comes from a path | [`extBeta_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/ExtCorrected.lean) |
| The second of these holds in every calculus with functions, although each beta rule is only a path. So the value rule holds exactly when extensionality of the trivial family is trivial, and extensionality can always be corrected so that it has the right values | [`extBeta_iff_refl`, `World.HasValues.extCorrected`](ComputationalPaths/Path/TypeTheory/DependentPath/ValueRuleEnough.lean) |
| For function spaces between single objects, without dependent functions, this can fail. In the path category of groupoids whose loops commute and have finite order, every two objects have a function space in which functions with homotopic values are homotopic. For some two objects, in each such space some homotopies between values do not come from homotopies between functions. In the terms of den Besten, all ordinary homotopy exponentials exist, but not all strong ones | [`evaluate_isExponential`, `not_isStrongExponential`](ComputationalPaths/Path/TypeTheory/AllExponentials.lean) |
| With dependent functions it can't fail, in any path category. If all ordinary homotopy Pi-types exist, they are all strong, and so are the function spaces between single objects: every homotopy between the values of two functions comes from a homotopy between the functions | [`IsPi.isStrongPi`](ComputationalPaths/Path/TypeTheory/OrdinaryPiStrong.lean), [`IsExponential.isStrongExponential`](ComputationalPaths/Path/TypeTheory/PiExponentials.lean) |
| Function spaces are already enough for this, if they exist over every object. If every two fibrations into the same object have an ordinary homotopy exponential over it, then all these exponentials are strong. So the groupoids whose loops commute and have finite order lack one of them, also one that can be named | [`IsSliceExponential.isStrongSliceExponential`, `not_isSliceExponential_pathsFrom`](ComputationalPaths/Path/TypeTheory/SliceExponentialsStrong.lean) |
| If all ordinary homotopy Pi-types exist, homotopies between functions are the same as homotopies between their values, up to homotopy. And functions into the total space of a fibration can be made in two steps, first a function into its base and then a function into the fibres over its values | [`IsPi.valueCell_bijective`](ComputationalPaths/Path/TypeTheory/PiFaithful.lean), [`IsPi.comp`](ComputationalPaths/Path/TypeTheory/PiComposites.lean) |
| Small groupoids are an example: they have all ordinary homotopy Pi-types. The groupoids whose loops commute and have finite order lack one that can be named, the product of the constant family of the roots of unity over the paths from the point. Whether a function type is strong does not depend on the path objects used to state it | [`SmallGroupoid.hasPi`](ComputationalPaths/Path/TypeTheory/SmallGroupoids.lean), [`not_isPi_pathsFrom`](ComputationalPaths/Path/TypeTheory/MissingPi.lean), [`isStrongPi_iff`](ComputationalPaths/Path/TypeTheory/StrongChoices.lean) |
| So with that rule and without functions, if no two cells have the same sides, these closed paths are exactly the derivations, and those from a trivial path to itself are the second homotopy group | [`twoPathEquiv`](ComputationalPaths/Path/TypeTheory/DependentPath/GeneratedPaths.lean) |
| The same holds with functions, if the calculus has exactly one value rule for extensionality too, and no expansion path next to the first of the two: the closed paths between two base paths are exactly the derivations | [`hom₂EquivTwoPath`](ComputationalPaths/Path/TypeTheory/DependentPath/PlotApart.lean) |
| With or without functions, among calculi without universe, rule for sets, separate triangles for every term and that expansion path, all derivations are kept apart exactly when no two cells have the same sides | [`derivations_apart_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/PlotApart.lean) |
| Counts decide equality of paths between paths, with functions, a univalent universe and natural numbers too: under the conditions of `hom₂EquivTwoPathGenerating`, two of these closed paths are connected exactly when they use each cell equally often at each place | [`connected_iff_cellCount`](ComputationalPaths/Path/TypeTheory/DependentPath/CellCounts.lean) |
| Cells with the same sides are no limit. Give each cell a name, a further edge that cuts it in two. This changes neither the equalities nor the derivations between the old paths, and no two cells have the same sides. So for every 2-complex the closed paths between two base paths, in the calculus with names and under the same rules, are exactly the derivations, also with functions, a univalent universe and natural numbers | [`namedEquiv`](ComputationalPaths/Path/Homotopy/TwoComplex/Named.lean), [`hom₂EquivNamed`](ComputationalPaths/Path/TypeTheory/DependentPath/NamedCells.lean) |
| An example: over the projective plane, where `a · a` is trivial, the path `a · a · a` becomes `a` by the relation at the first two steps or at the last two. The two derivations have different counts, and their terms are not connected, also with functions, a univalent universe and natural numbers | [`TwoWays.uses_ne`, `TwoWays.cancel_not_connected`](ComputationalPaths/Path/TypeTheory/DependentPath/TwoWays.lean) |
| The triangle rule for the pair `(x, y)` alone gives the triangle for every term in `x` and `y` | [`Connected.triangle`](ComputationalPaths/Path/TypeTheory/DependentPath/TriangleAll.lean) |
| Equal derivations over a 2-complex have connected terms, in every calculus of this kind | [`connected_of_derivEq`](ComputationalPaths/Path/TypeTheory/DependentPath/DerivationsCoherent.lean) |
| With a universe, and without functions, the triangle rule for the universe and the rule for sets, the cells do not generate all closed paths between two base paths. `unpack (pack (unpack x))` becomes `unpack x` in two ways, and they give infinitely many closed paths from `refl v` to itself at each vertex | [`not_cells_generate_of_universe`, `infinite_twoPath_of_universe`](ComputationalPaths/Path/TypeTheory/DependentPath/UniverseLoops.lean) |
| With that triangle rule they do, also with a univalent universe, functions and natural numbers: without the rule for sets and separate triangles for every term, the cells generate all closed paths between two base paths, if the calculus has the triangle rule for pairs, a value rule for extensionality in case it has functions, and the triangle rule for the universe in case it has one. With both value rules, or with an expansion path for extensionality, it also needs the laws below. Numbers need no rule of their own | [`Families.Generating.exists_derivTerm`](ComputationalPaths/Path/TypeTheory/DependentPath/UniversePaths.lean) |
| Without functions this condition is exact, with a universe or without one: the cells generate all closed paths between two base paths if and only if the calculus has the triangle rule for pairs, no separate triangle for every term, and the triangle rule for the universe in case it has one | [`cells_generate_iff_of_not_functions`](ComputationalPaths/Path/TypeTheory/DependentPath/UniverseExact.lean) |
| With functions, a universe and natural numbers together it is exact as well, for calculi without the rule for sets and without a separate triangle for every term: the cells generate all closed paths between two base paths if and only if the calculus has the triangle rule for pairs, a value rule for extensionality in case it has functions, the triangle rule for the universe in case it has one, and the laws below in case it has both value rules or an expansion path for extensionality | [`cells_generate_iff_generating`](ComputationalPaths/Path/TypeTheory/DependentPath/Corner/Exact.lean) |
| So for functions it does not matter which of the two value rules the calculus has, but without a law between them it matters that it has only one. With both of them, and no law between them, there is a closed path from `refl v` to itself that no derivation gives | [`bothRules_not_derivation`, `cells_generate_iff_one_value_rule`](ComputationalPaths/Path/TypeTheory/DependentPath/Corner/Exact.lean) |
| One law removes this path: for the family of the trivial paths, the path that the full value rule gives is the one that the simple value rule gives. With the other rules above, a calculus with both value rules has this law exactly when the cells generate all closed paths between two base paths | [`cells_generate_iff_extReflTriangle`](ComputationalPaths/Path/TypeTheory/DependentPath/Corner/Exact.lean) |
| An expansion path for extensionality connects every path between two functions with the one that extensionality makes from its values. With the value rule and this expansion path, and no law between them, there is again a closed path from `refl v` to itself that no derivation gives. One law removes it: the value of the expansion path is the path that the value rule gives. With the other rules above, the cells generate all closed paths between two base paths exactly when the calculus has this law | [`expansionLoop_not_derivation`, `cells_generate_iff_extTriangle`](ComputationalPaths/Path/TypeTheory/DependentPath/Corner/Exact.lean) |
| The triangle rule for pairs belongs to pairs with two projections and a separate eta path. If pairs have an elimination rule with one computation path instead, and no projections, no rule for pairs is needed. Every closed path between vertices is a base path exactly when the calculus has no functions or a value rule for extensionality, and every closed number has a path to a numeral exactly when this holds or there is no universe | [`SplitOnly.coherent_iff`, `SplitOnly.exists_numeral_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/PairElimination.lean) |
| For such pairs the cells generate all closed paths between two base paths under the conditions above for functions and a universe alone, or with the rule for sets. Without functions and a universe there is no condition. All derivations are kept apart exactly when no two cells have the same sides, if there is no rule for sets | [`SplitOnly.cells_generate_iff`, `SplitOnly.cells_generate_of_not_functions`, `SplitOnly.derivations_apart_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/Corner/PairElimination.lean) |
| The same extra closed paths exist for the rules of a published theory, taken as they are printed: the propositional type theory of Spadetto ([arXiv 2303.05623](https://arxiv.org/abs/2303.05623)), over any graph of atomic terms and paths. With pairs given by projections there is a closed path at an atomic term that the given paths do not make. For both printed forms of pairs, the computation and expansion paths of extensionality make a closed path from `refl v` to itself that is not connected to the trivial one. This does not touch the conservativity theorem of that paper, which is about types built from atomic types that are provably sets | [`Printed.etaLoop_not_connected`](ComputationalPaths/Path/TypeTheory/DependentPath/Printed/PairLoop.lean), [`Printed.expansionLoop_not_connected`](ComputationalPaths/Path/TypeTheory/DependentPath/Printed/ExpansionLoop.lean) |
| All derivations are kept apart exactly when no two cells have the same sides, also with functions, a univalent universe and natural numbers. So under these rules, with numbers too, the closed paths between two base paths are exactly the derivations | [`derivations_apart_iff_universe`, `hom₂EquivTwoPathGenerating`](ComputationalPaths/Path/TypeTheory/DependentPath/Corner/Apart.lean) |
| If the presentation is a graph with a set of pairs of parallel paths, each pair is one cell, and there is no condition on the relations. Among the calculi without the rule for sets and without a separate triangle for every term, the closed paths between base paths are exactly the derivations if and only if the calculus has the rules above | [`derivationsEquivTwoPath`, `exactly_derivations_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/RelationPairs.lean) |
| With a separate rule for every term there would be infinitely many closed paths from `refl v` to itself at each vertex, even without relations | [`infinite_twoPath`](ComputationalPaths/Path/TypeTheory/DependentPath/TriangleLoops.lean) |
| In a context that assumes points of the base, paths between them and points of families, the variables behave like further vertices, edges and points. Two composites of edges and variables are connected exactly when the presented groupoid with these additions makes them equal, and two base paths exactly when the groupoid makes them equal without the additions | [`connected_ctxPath_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/OpenPaths.lean), [`connected_quote_iff_of_generated`](ComputationalPaths/Path/TypeTheory/DependentPath/OpenOldPaths.lean) |
| In all these contexts every path between two vertices or variables is a composite, under exactly the condition of `coherent_iff`, and every path between two composites comes from a derivation, under exactly the condition of `cells_generate_iff_generating` | [`coherent_iff_open`, `generating_iff_open`](ComputationalPaths/Path/TypeTheory/DependentPath/OpenPaths.lean) |
| The same holds for pairs with an elimination rule and no projections, with the conditions for closed terms. Pairs need no rule there either | [`SplitOnly.coherent_iff_open`, `SplitOnly.cells_generate_iff_open`, `SplitOnly.ctxDeriv_connected_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/OpenPairElimination.lean) |
| So composition is the only way to get a path from `x` to `z` out of paths from `x` to `y` and from `y` to `z`, and without relations any two paths between the same composites are connected | [`Families.Coherent.composition_unique`, `Families.Generating.connected_of_no_cells`](ComputationalPaths/Path/TypeTheory/DependentPath/OpenExamples.lean) |
| With a variable for a number, for a path from `0` to `1` or for a function on the base this fails | [`numberPath_not_connected`, `connected_quote_of_zero_one`, `functionPoint_not_connected`](ComputationalPaths/Path/TypeTheory/DependentPath/OpenLimits.lean) |
| A constant added to a calculus adds nothing, that is, each term that uses it and has an old type is connected to an old term, exactly when the choices for it are unique up to paths. The same holds for a constant together with a path that comes with it. Rules for all types at once are not covered | [`addsNothing_iff`, `addsNothing₂_iff`](ComputationalPaths/Path/TypeTheory/DependentPath/AddedConstants.lean) |
| So a new path between two vertices always adds something. It is not enough to look at paths between vertices: a new point of a family without points creates none, but no old term is connected to it | [`path_adds`, `point_adds_no_basePath`, `point_adds`](ComputationalPaths/Path/TypeTheory/DependentPath/AddedConstants.lean) |

**Higher structure.**

| Result | Lean name |
|---|---|
| Computational paths form a weak omega-groupoid in all dimensions ([scope](docs/FULL_OMEGA_COMPLETION_AUDIT.md)) | [`fullWeakOmegaGroupoid`](ComputationalPaths/Path/OmegaGroupoid/NativeWeakOmegaGroupoid.lean) |
| Pentagons, interchange and naturality connect all parallel associativity traces ([scope](docs/ASSOCIATIVITY_HIGHER_COHERENCE.md)) | [`AssocHigher.allParallel`](ComputationalPaths/Path/OmegaGroupoid/AssocHigher.lean) |

**Continuous paths.** In these results a path is a continuous map from the interval.

| Result | Lean name |
|---|---|
| Loops in the `n`-torus up to homotopy are `ℤⁿ`, also as a topological group | [`loopQuotContinuousMulEquivIntVector`](ComputationalPaths/Path/Topology/FiniteTorusWinding/Classification.lean) |
| The fundamental group of two circles joined at a point is free on two generators | [`RoseFundamentalGroup.freeGroupEquiv`](ComputationalPaths/Path/Topology/RoseFundamentalGroup.lean) |
| A certified solver for preimages of loop classes under an integer matrix is correct ([scope](docs/CERTIFIED_TORUS_PREIMAGES.md)) | [`solve_topologically_correct`](ComputationalPaths/Path/Topology/CertifiedTorusPreimage.lean) |

## What is not claimed

- **`PathRwQuot` has no nontrivial fundamental groups.** Every loop quotient is trivial, for
  every type. The groups above belong to presentations and to continuous paths. The older
  `circlePiOneEquivInt` and `torusPiOneEquivIntProd` are about loop expressions identified by
  winding number. Those quotients are not equivalent to the loop quotients of `Circle` and
  `Torus` (`no_circle_genuine_synthetic_bridge`, `no_torus_genuine_synthetic_bridge`).
- **The weak omega-groupoid is not evidence of higher homotopy.** From dimension three up, a
  cell is determined by its boundary.
- **Confluence and termination are proved for the ten rules above**, not for all 77.
- This is not homotopy type theory. Equality is Lean's proof-irrelevant `Eq`, and the library has
  no univalence for Lean's own types. The univalence above is a theorem about a calculus that
  is defined inside Lean.

[`ERRATA.md`](ERRATA.md) corrects earlier descriptions of the library, including those in
the book and in arXiv:2511.19142.

## Build

Install [elan](https://github.com/leanprover/elan), which provides the Lean version in
`lean-toolchain`. Then:

```bash
git clone https://github.com/Arthur742Ramos/ComputationalPathsLean.git
cd ComputationalPathsLean
lake exe cache get     # prebuilt Mathlib, before the first build
lake build             # the whole library
```

`scripts/fetch-mathlib-cache.sh` downloads only the Mathlib files that the library imports.
To build one module, name it: `lake build ComputationalPaths.Path.CompPath.CirclePresented`.

The current source uses Lean and Mathlib 4.37.1. Until a source revision with that
toolchain has a verified downstream Git consumer receipt, the following earlier tested
development snapshot remains available for projects using **Lean 4.33.0**. Add the
dependency to `lakefile.lean`; this historical revision has a successful
[full library build](https://github.com/Arthur742Ramos/ComputationalPathsLean/actions/runs/51977184211).

```lean
require computational_paths from git
  "https://github.com/Arthur742Ramos/ComputationalPathsLean.git" @ "7cde7280b5b54c54e4ca2e0a36ebac535258dc61"
```

`import ComputationalPaths.Basic` gives the core definitions, and `import ComputationalPaths`
gives everything. Prefer a narrower import when you only need a particular result.
The current source carries version 0.5.0; the newest version tag is still
[v0.4.2](https://github.com/Arthur742Ramos/ComputationalPathsLean/tree/v0.4.2), which uses
Lean 4.24.0. The commit above is a development snapshot, not a tagged release.
See the [getting-started guide](docs/GETTING_STARTED.md) for checked example source and an
import map.

## Where things are

| Place | Contents |
|---|---|
| `ComputationalPaths/Path/Basic/`, `ComputationalPaths/Path/Rewrite/` | paths, rewrite rules, quotients and tactics |
| `ComputationalPaths/Path/CompPath/`, `ComputationalPaths/Path/Homotopy/` | presented spaces, loop spaces and fundamental groups |
| `ComputationalPaths/Path/TypeTheory/` | path induction, raw and typed calculi |
| `ComputationalPaths/Path/OmegaGroupoid/` | higher cells and coherence |
| `ComputationalPaths/Path/Topology/` | continuous paths and applications |
| other folders of `ComputationalPaths/` | companion developments in algebra, geometry and category theory |
| `Challenge.lean`, `Solution.lean` | the Palomar certificate |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | the layers of the library and its import hubs |
| [`docs/axioms.md`](docs/axioms.md) | axioms, and which typeclass assumptions hold or fail |
| [`paper/`](paper/README.md) | manuscripts and how to build them |

## Palomar certificate

Eight theorems about associativity rewriting on Mathlib's free magmas are packaged for
independent checking: termination, normal forms, confluence, completeness for two standard
semantics, and two different routes around Mac Lane's pentagon.
[`Challenge.lean`](Challenge.lean) states them, with a deliberate `sorry` for each proof, and
[`Solution.lean`](Solution.lean) proves them.
[The certificate note](docs/ASSOCIATIVITY_COHERENCE_CERTIFICATE.md) explains the scope.
`scripts/check-palomar-associativity.sh` runs the checks.

## Contributing and citing

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for the rules and the checks to run, and
[`CITATION.cff`](CITATION.cff) for how to cite the library. Its authors are Arthur Freitas
Ramos, David Barros Hulak and Ruy J. G. B. de Queiroz. The license is [MIT](LICENSE).
[`CHANGELOG.md`](CHANGELOG.md) says what changed since the last release.

## References

- de Queiroz, de Oliveira & Ramos, *Propositional equality, identity types, and direct computational paths* (SAJL, 2016)
- Ramos, de Queiroz & de Oliveira, *On the Identity Type as the Type of Computational Paths* (IGPL, 2017)
- de Veras, Ramos, de Queiroz & de Oliveira, *On the Calculation of Fundamental Groups in HoTT by Means of Computational Paths* (arXiv:1804.01413)
- Licata & Shulman, *Calculating the Fundamental Group of the Circle in Homotopy Type Theory* (LICS, 2013)
- Lumsdaine, *Weak ω-categories from intensional type theory* (TLCA, 2009)
- van den Berg & Garner, *Types are weak ω-groupoids* (PLMS, 2011)
