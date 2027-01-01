# Changelog

The main changes for people who use the library. Corrections to what earlier texts said about
it are in [`ERRATA.md`](ERRATA.md).

## Unreleased

### Toolchain

- Upgrade the development source, Mathlib and the optional API generator to 4.37.1.
  The earlier 4.33.0 source snapshots use their original toolchain.

### New results

- Derivations over a 2-complex (`ComputationalPaths.Path.Homotopy.TwoComplex`): how two base paths
  are identified, up to the laws of a 2-groupoid. Two derivations are equal exactly when they use
  each cell equally often at each place (`derivEq_iff_uses`), and the counts that occur are the
  solutions of one linear equation (`exists_uses_iff`, `hom₂Equiv`). So the second homotopy
  group is the kernel of the boundary (`piTwoEquiv`), for every 2-complex.
- In the usual presentation of a compact surface any two derivations of the same equality are
  equal, except for the sphere and the projective plane (`surface_aspherical_iff`). There the
  second homotopy group is `ℤ` (`spherePiTwo`, `projectivePlanePiTwo`). The proof uses a
  criterion for general 2-complexes (`aspherical_of_private`).
- Two base paths with the same ends are equal by the groupoid laws exactly when their words are
  equal in the free group on the edges (`baseEq_iff_word`).
- A dependent type theory over a presented groupoid, with families that vary along paths,
  dependent pairs and a rule for path induction
  (`ComputationalPaths.Path.TypeTheory.DependentPath`). The theorems say that these rules
  identify no loops, and that transport carries points exactly where the edges carry them.
- Without a triangle rule for pairs that calculus has closed loops that are not base paths,
  because its two computations of a projection of a pair are not connected
  (`etaLoop_not_connected`). With the rule, closed paths between vertices are exactly the arrows
  of the presented groupoid (`exists_connected_quote`, `presentedEquivClosed`).
- With the triangle rule the closed points of a family are the transports of the given points
  along base paths (`exists_connected_transport`, `familyEquivClosed`). They can be more than the
  given points: one given point and no rule for the edges gives the universal cover
  (`coverEquivClosed`).
- Paths between paths are not unique in that calculus. A relation between a path and itself
  gives a path between paths that is not connected to the trivial one, and its integer powers
  are all different (`rel_not_connected_refl`, `intEmbedding_injective`). The proof is a second
  model, in abelian groups with a differential (`Derivable.chain`).
- The calculus without functions and universe keeps apart the derivations over a 2-complex that
  are not equal, if no two cells have the same sides (`TwoPath.toHom₂_surjective`,
  `derivEq_of_connected`). Every derivation has a term there (`derivTerm`). The proof is a model
  with coefficients that follow the loops of the base (`Derivable.coef`).
- Conversely, equal derivations have connected terms, in every calculus of this kind
  (`connected_of_derivEq`). The points, paths and paths between paths of a type form a bicategory
  whose arrows have inverses (`ComputationalPaths.Path.TypeTheory.DependentPath.PathBicategory`).
  In every such bicategory all uses of the groupoid laws between two base paths have the same
  2-cell (`TwoComplex.Reading.law_unique`), and equal derivations have equal 2-cells
  (`TwoComplex.Reading.deriv_eq`).
- The vertices with a path from a given point of the base form a groupoid, whose arrows are base
  paths with a path between paths, up to derivations (`DependentPath.World.Data`). They detect
  whether a path between paths comes from a derivation (`World.Data.ofPath_eq_iff`), and
  restriction to the start of a path is an equivalence (`World.Data.res_base_isEquivalence`).
- The types without universe have values over all contexts, which extend these data to pairs, to
  dependent functions and to paths of every dimension (`DependentPath.Value`,
  `DependentPath.Code`). Values lift along a path in exactly one way (`Code.Good.lift`,
  `Code.Good.lift_unique`), and a value over two squares that meet is given by its parts. So the
  values behave like a fibration, for functions too (`Code.Good.nice`).
- The cells generate all paths between paths. In that calculus with the triangle rule for pairs,
  and without a universe and the rule for sets, every closed path between two base paths is
  connected to the term of a derivation from the cells (`exists_connected_derivTerm`). The calculus
  may have dependent functions with extensionality, if it has the value rule `fnExtBeta` too. If
  there are no functions and no two cells have the same sides, the closed paths are exactly the derivations (`twoPathEquiv`),
  and two of them are connected exactly when they use each cell equally often at each place
  (`connected_iff_cellUses`). Over an aspherical complex they are unique
  (`connected_of_aspherical`).
- That theorem needs the triangle rule. Without it there are infinitely many closed paths from
  `refl v` to itself, also without cells (`infinite_twoPath_of_not_triangle`), because the new loop
  of `etaLoop_not_connected` can be exchanged with itself. So for the calculi without functions the
  condition is exact (`cells_generate_iff`).
- With functions that theorem also needs the value rule `fnExtBeta`: among the calculi without
  universe, rule for sets and `TriangleAll`, the cells generate all paths between base paths exactly
  in the coherent ones (`cells_generate_iff_coherent`). The proof uses a new model with functions, in
  which types are sets with continuous families and paths between paths are not unique (`Plot.sound`).
- With a universe that theorem fails, for calculi without functions, the rule for sets and the
  optional rule `Derivable.codeTriangle`: the two
  ways from `unpack (pack (unpack x))` to `unpack x` are not connected, and they give infinitely many
  closed paths from `refl v` to itself (`infinite_twoPath_of_universe`). The simplest of them does not
  come from the cells (`not_cells_generate_of_universe`). The proof is a model in abelian groups in
  which the differential of a type depends on the points of the universe (`Derivable.shaped`).
- An optional triangle rule for the universe, `Derivable.codeTriangle` (if the families have
  `CodeTriangle`): the two ways from `unpack (pack (unpack x))` to `unpack x` agree. It adds no loops
  (`coherent_iff` allows it). It holds for a type exactly when the two ways from
  `pack (unpack (pack a))` to `pack a` agree (`codeTriangle_iff_pack`), and the step `packUnpack`
  can be corrected so that it satisfies the rule (`Connected.packCorrected_triangle`).
- With that rule the cells generate all paths between paths in a calculus with a univalent universe
  too, with or without functions and natural numbers (`Families.Generating.exists_derivTerm`). The
  calculus needs the triangle rule for pairs, the value rule `fnExtBeta` if it has functions, and
  `Derivable.codeTriangle` if it has a universe; it has neither the rule for sets nor `TriangleAll`.
  Without functions these rules are also needed, so there the condition is exact
  (`cells_generate_iff_codeTriangle`, `cells_generate_iff_of_not_functions`). Over an aspherical
  complex paths between paths are unique (`Families.Generating.connected_of_aspherical`).
- The same condition is exact with functions, a universe and numbers together, among the calculi
  without the rule for sets and `TriangleAll` (`cells_generate_iff_generating`). With the rule for sets
  the cells always generate all these paths (`cells_generate_iff_sets_or_generating`). Without it all
  derivations are kept apart exactly when no two cells have the same sides
  (`derivations_apart_iff_universe`), and then, under the three rules, the closed paths between base
  paths are the derivations (`hom₂EquivTwoPathGenerating`). The proof
  is a model of the calculus with functions and a univalent universe, in the folder
  `Path/TypeTheory/DependentPath/Corner/`. It follows the cubical model of Cohen, Coquand, Huber and
  Mörtberg, arXiv:1611.02108, with the axioms of Orton and Pitts, arXiv:1712.04864. Its base is a
  space with a given first and second homotopy group. The model also has natural numbers. So with
  numbers too, derivations are kept apart under the same condition, and each of the three rules is
  needed (`Families.rules_of_cells_generate`).
- Extensionality has two value rules, and one of them is enough. The simple rule `fnExtRefl`
  (`Families.ExtRefl`) says that extensionality of the trivial family is the trivial path. With it in
  place of `fnExtBeta` the calculus also has no new paths between vertices, and the cells generate
  all paths between paths (`Families.Generating.withFunctions_extRefl`). With both rules and no law
  between them this fails (`bothRules_not_derivation`), so without such a law the condition is
  exactly one of the two (`cells_generate_iff_one_value_rule`). `Families.Coherent.extBeta` now asks for one of the two
  rules, and `Families.Generating` and `Families.Cellular` have the field `oneValueRule`.
- An optional law for the two value rules, `fnExtReflTriangle` (`Families.ExtReflTriangle`): for the
  family of the trivial paths, the step `fnExtBeta` is connected with the path that the simple value
  rule gives (`Tm.valueRuleRefl`). A calculus with functions and both rules has this law exactly when
  the cells generate all paths between paths, given the other rules
  (`cells_generate_iff_extReflTriangle`, `Families.Generating.withBothValueRules`). So the field
  `oneValueRule` of `Families.Generating` now asks for the law if both rules are there, and
  `cells_generate_iff_one_value_rule` is for calculi without it. `derivations_apart_iff` and the
  other results of the model with spaces have the assumption `Families.PlainExt`. The conditions in
  `expansionLoop_not_derivation` are fewer. All results hold as before for calculi without the law,
  which is the default.
- An optional expansion path for extensionality, `fnExtEta` (`Families.ExtEta`): every path between
  functions is connected with the one that extensionality makes from its values. Next to the value
  rule `fnExtBeta` it gives a closed path that no derivation gives (`expansionLoop_not_derivation`),
  unless the calculus has the triangle rule `fnExtTriangle` (`Families.ExtTriangle`), which says that
  the value of the expansion path is the path that the value rule gives. That rule is needed and
  enough (`cells_generate_iff_extTriangle`). So `Families.Generating` has the field `extTriangle`,
  and `Families.Cellular` has the field `noExtEta`. The results of the model with spaces
  (`cells_generate_iff_coherent`, `derivations_apart_iff`) and `cells_generate_iff_one_value_rule`
  have an assumption on the expansion path. All of them hold as before for calculi without it, which
  is the default.
- Pairs with an elimination rule in place of the projections need no rule of their own. The calculus
  without projections is a separate judgement, `SplitOnly.Derivable`: its rules for pairs are `split`
  and one computation path `splitBeta`. There the condition for loops is only the one for functions
  (`SplitOnly.coherent_iff`), and the conditions for paths between paths are only those for functions
  and a universe (`SplitOnly.cells_generate_iff`). So without functions and a universe there is no
  condition (`SplitOnly.cells_generate_of_not_functions`). Numbers and derivations are covered too
  (`SplitOnly.exists_numeral_iff`, `SplitOnly.derivations_apart_iff`). The proof makes the
  projections, their paths and the triangle rule from the elimination rule
  (`Derivable.splitTriangle`), and translates the calculus with projections into the one without
  (`Derivable.unproj`).
- The two rules `split` and `splitBeta` are also an option of the calculus with projections
  (`Families.Split`), and all results on that calculus hold with them, except those for calculi with
  pairs only: `Families.Basic` has the field `noSplit`, and `pairsOnly_iff` assumes `¬ S.Split`.
  Calculi without the option are the default.
- Natural numbers need no rule of their own for this: `Families.Generating` does not ask for a
  calculus without numbers, and numbers can be added to every such calculus
  (`Families.Generating.withNumbers`). The value of a recursion at a number is moved from its
  numeral along a path, and values that depend on the choice of this path glue to one value that
  does not (`Code.Good.glues`, in `Descent.lean` to `DescentCodes.lean`). For this the value of a
  point of the base has data in all later worlds (`BaseData.lean`); `Dots.net`, `Dots.net_dots` and
  `Net.assocArr` are deprecated in favour of `Corners.net`, `Corners.net_dots` and `Spot.assoc`.
- The theorems on closed terms hold in every context that assumes points of the base, paths between
  them and points of families: the variables behave like further generators
  (`connected_ctxPath_iff`, `coherent_iff_open`, `generating_iff_open`, `ctxDeriv_connected_iff`).
  Such assumptions make no two base paths equal (`connected_quote_iff_of_generated`). So composition
  of two variable paths is unique, loops at a variable point are trivial, and without relations every
  diagram of composites commutes (`Families.Coherent.composition_unique`,
  `Families.Coherent.loop_connected_refl`, `Families.Generating.connected_of_no_cells`). It fails
  with a variable for a number, a function, or a path from `0` to `1`
  (`numberPath_not_connected`, `functionPoint_not_connected`, `connected_quote_of_zero_one`). The
  proof translates one calculus into another by replacing constants (`Exp.tr`,
  `Derivable.trStable`). The calculus without projections has the same theorems, with its own
  conditions (`SplitOnly.coherent_iff_open`, `SplitOnly.cells_generate_iff_open`,
  `SplitOnly.ctxDeriv_connected_iff` in `OpenPairElimination.lean`).
- The extra closed paths for the rules of a published theory. `DependentPath/Printed/` takes the
  rules of propositional type theory as Spadetto prints them (arXiv:2303.05623, Figures 3, 5, 7 and
  9; the same rules for functions are in arXiv:2507.07208, Figure 3), over any graph of atomic terms
  and paths. They differ from the rules of this library in the form of path induction, in the
  direction of three steps and in the form of the value rule, and a translation keeps all of them
  (`Printed.Derivable.tr`). With pairs given by projections there is a closed path at an atomic
  term that the given paths do not make (`Printed.etaLoop_not_connected`). For both printed forms of
  pairs there is a closed path from `refl v` to itself that is not connected to the trivial one
  (`Printed.expansionLoop_not_connected`). The conservativity theorem of that paper is about types
  built from atomic types that are provably sets, so it is not affected.
- When an added constant creates nothing (`AddedConstants.lean`). Each term that uses a new constant of
  type `D` and has an old type is connected to an old term exactly when `D` is contractible
  (`addsNothing_iff`), and the same for two constants and the type of pairs (`addsNothing₂_iff`). A
  constant with a path to it from an old term adds nothing (`addsNothing₂_singleton`), and neither
  does a function whose values are unique up to paths (`Contractible.pi_addsNothing`). A new path
  between two vertices always adds something (`path_adds`). A new point of a family can add something
  without creating a path between vertices (`point_adds_no_basePath`, `point_adds`). Rules for all
  types at once are not covered.
- What the two rules say. The eta step of pairs can be corrected so that it satisfies the triangle
  rule, in every calculus (`Connected.etaCorrected_triangle`), and the rule says that the eta step of
  a pair is the path of its two beta steps (`triangle_iff_pairEta`). A path between functions is
  determined by its values, also without the value rule (`Connected.of_values`). The value rule
  holds exactly when extensionality of the trivial family is trivial and every family of paths
  between the values of two functions comes from a path (`extBeta_iff`).
- The second condition always holds: in every calculus with functions, each family of paths between
  the values of two functions comes from a path (`World.exists_hasValues`). So the value rule holds
  exactly when extensionality of the trivial family is trivial (`extBeta_iff_refl`), and
  extensionality can always be corrected so that it has the right values
  (`World.HasValues.extCorrected`). For type theories whose beta rule is an equation this is a
  theorem of Voevodsky, written up by Lumsdaine; here every beta rule is only a path.
- For function spaces between single objects the second condition can fail. Small groupoids whose
  loops commute and have finite order form a path category (`TorsionGroupoid`, with the axioms in
  `PathCategory`). In it every two objects have an ordinary homotopy exponential
  (`evaluate_isExponential`), but the natural numbers and the roots of unity have no strong one
  (`not_isStrongExponential`), in the sense of den Besten, arXiv:2010.14313, Definition 4.4. For
  these two the sequences with a common finite order are an ordinary one (`value_isExponential`).
- With dependent functions it can't fail. If a path category has an ordinary homotopy Pi-type for every
  two composable fibrations, all its ordinary homotopy Pi-types are strong (`IsPi.isStrongPi`,
  `hasPi_iff_strong`), in the sense of den Besten, Definition 4.5, and so are its ordinary homotopy
  exponentials (`IsExponential.isStrongExponential`). So the category of `TorsionGroupoid` does not have
  all ordinary homotopy Pi-types (`not_hasPi_torsionGroupoid`). The files `PathCategoryLifting.lean` and
  `PathCategoryCells.lean` develop the homotopy theory of path categories that this needs.
- Three facts about these Pi-types. The path category of small groupoids has all ordinary homotopy
  Pi-types, so they are all strong (`SmallGroupoid.hasPi`, `SmallGroupoid.sections_isStrongPi`). The
  category of `TorsionGroupoid` lacks the product of the constant family of the roots of unity over the
  paths from the point, by a direct proof (`not_isPi_pathsFrom`). Whether an exponential or a Pi-type
  is strong does not depend on the path objects or on the action of evaluation on paths
  (`isStrongExponential_iff`, `isStrongPi_iff`).
- Function spaces over every object are enough. If every two fibrations into the same object have an
  ordinary homotopy exponential over it, then all these exponentials are strong
  (`IsSliceExponential.isStrongSliceExponential`, `hasSliceExponentials_iff_strong`), and so are the
  ordinary homotopy exponentials of two objects (`IsExponential.isStrongExponential_of_slices`). So
  the path category of the small torsion groupoids lacks one of them
  (`not_hasSliceExponentials_torsionGroupoid`, `not_isSliceExponential_pathsFrom`). Homotopy Pi-types
  may be tested on fibrations only (`isPi_of_fibrations`).
- The dependent calculus over a presented groupoid can have natural numbers, if its families have
  `Numbers`. Recursion computes by paths, and the type of numbers has a code in the universe. With a
  universe, every closed number has a path to a numeral exactly when the calculus has the triangle
  rule for pairs and, if it has functions, the value rule for extensionality (`hasNumerals_iff`).
  Without a universe this holds in every calculus (`hasNumerals_of_not_universe`). The numeral is
  unique (`Families.Coherent.existsUnique_numeral`). Every path from a numeral to itself is trivial,
  in every context (`loop_numeral`). `coherent_iff` covers calculi with numbers too.
  `Families.Basic` and `Families.Cellular` have one more field, `noNumbers`, and some theorems about
  paths between paths assume that there are no numbers, for example `derivations_apart_iff`,
  `pairsOnly_iff` and `cells_generate_iff_of_not_functions`.
- The proof that every closed number of a coherent calculus has a path to a numeral uses no choice
  now, with a univalent universe too (`Families.Coherent.hasNumerals`). Typing is decidable if
  equality of raw terms, the relations and the options are (`Exp.infer`, `Exp.infer_iff_tm`). So a
  function finds the numeral of a closed number and a path to it, by search
  (`Families.Coherent.findNumeral`), and it is decidable whether two closed numbers are connected
  (`Families.Coherent.connected_iff_value_eq`).
- Two consequences of all ordinary homotopy Pi-types. Taking values is a bijection from the homotopies
  between two functions to those between their values (`IsPi.valueCell_bijective`,
  `IsExponential.actCell_bijective`). And the Pi-type of a composite of fibrations can be made in two
  steps, also for exponentials (`IsPi.comp`, `IsExponential.isStrongExponential_of_isPi`).
- Functions keep derivations apart. Among the calculi without universe, rule for sets and
  `TriangleAll`, connected terms of derivations come from equal derivations exactly when no two cells
  have the same sides (`derivations_apart_iff`). So in the calculi where the cells generate all paths
  between base paths, with functions or without, these paths are exactly the derivations
  (`hom₂EquivTwoPath`), and those from a trivial path to itself are the second homotopy group
  (`piTwoEquivTwoPath`). The proof counts how often a square covers a projective line at each place,
  in a space whose loops are those of the 2-complex (`Plot.count_derivTerm`).
- Cells with the same sides are no limit. In `TwoComplex.named` each cell has a name, a further edge
  that cuts it in two, and no two cells have the same sides (`named_apart`). The equalities between
  the old paths are the same (`toNamed_eq_iff`), and so are the derivations (`namedEquiv`). So for
  every 2-complex the closed paths between two base paths, in the calculus with names, are exactly
  the derivations (`hom₂EquivNamed`), and those from a trivial path to itself are the second homotopy
  group (`piTwoEquivNamed`). For a set `K` of cells with trivial sides this is the free abelian group
  on `K` (`spheresTwoPath`). The calculus may have functions, a univalent universe and numbers.
- For a presentation by a graph and a set of pairs of parallel paths there is no condition on the
  relations: among the calculi with neither the rule for sets nor `TriangleAll`, the closed paths
  between base paths are exactly the derivations if and only if the calculus has the three rules
  (`derivationsEquivTwoPath`, `exactly_derivations_iff`).
- Counts decide equality of paths between paths with functions, a univalent universe and numbers too:
  under the three rules two closed paths between base paths are connected exactly when they use each
  cell equally often at each place (`connected_iff_cellCount`). With numbers or a universe the count
  is not the one that `cellUses` reads off the term (`exists_cellUses_ne_of_numbers`,
  `exists_cellUses_ne_of_universe`). An example over the projective plane, where `a · a` is
  trivial: the two ways to simplify `a · a · a` to `a` have different counts, and their terms are not
  connected (`TwoWays.uses_ne`, `TwoWays.cancel_not_connected`).
- The points of a family need not form a set in that calculus. Over the disc, whose closed loops
  are all trivial, a family with one given point has a different loop at it for each integer
  (`disc_family_loops`).
- The triangle rule of that calculus now applies to the pair of the two components only, and the
  triangle for every other term is a theorem (`Connected.triangle`). The earlier form, with a term
  of its own for every `h`, gives infinitely many paths from the trivial loop to itself at every
  vertex, also without relations (`infinite_twoPath`). It is still there as an option,
  `Families.TriangleAll`. The triangles of the
  earlier form connect only terms that the new form connects as well.
- An optional rule in that calculus, `Derivable.isSet`, that types with a code are sets (if the
  families have `Sets`). It adds no loops and identifies none, and with it paths between paths
  are unique, so the closed terms describe the presented groupoid completely
  (`Families.Coherent.presented_groupoid`).
- Dependent functions with extensionality in that calculus, if its families have `Functions`.
  The groupoid model covers them (`Derivable.sound`), so loops and points of families are still
  not identified. Extensionality adds a closed loop at every vertex that is no base path
  (`extLoop_not_connected`), because no rule computes the values of its paths.
- One more rule removes all of these loops: the value at `a` of the path that extensionality makes
  from `h` is connected to `h a` (`Derivable.fnExtBeta`, if the families have `ExtBeta`). So
  every closed path between vertices is a base path exactly when the calculus has the triangle
  rule for pairs and, if it has functions, this value rule (`coherent_iff`). A universe makes no
  difference, with univalence or without it.
- In that calculus a raw term has at most one type in a context (`Derivable.unique`).
- A universe in that calculus, if its families have `Universe`, with codes for families, identity
  types, and pairs and functions of these. With functions it is univalent. The groupoid model
  covers it, so loops and points of families are still not identified. Transport along a path of
  codes is transport in the type (`transport_codePath`), and the double cover of the circle gives
  a loop in the universe that is not trivial (`codeLoop_not_refl`).
- With functions and that universe, the calculus has full univalence. Neither the value rule for
  extensionality nor the rule that types with a code are sets is needed. In every context,
  two paths between codes are connected exactly when their transports are connected at a variable
  (`univ_connected_iff`), and every path between codes comes from a function with an inverse
  (`exists_connected_ua`), which determines it (`ua_connected_iff`).

## 0.5.0 source version, December 25, 2026

This is a source version milestone, not a tagged release.

### New results

- The weak omega-groupoid of computational paths in all dimensions (`fullWeakOmegaGroupoid`),
  and the coherence of all parallel associativity traces (`AssocHigher.allParallel`).
- A calculus of typed paths with products and functions: coherence, the independence of its two
  triangle rules, and a description of its terms in every context.
- Fundamental groups of the presented circle, torus and Klein bottle as groups, and proofs that
  the figure-eight and genus-2 groups are not commutative.
- Continuous paths: loops of the `n`-torus, the free fundamental group of two circles joined at a
  point, and a certified solver for preimages of loop classes under an integer matrix.
- Eight theorems about associativity rewriting, packaged as a Palomar certificate.

### Changed

- This milestone used Lean and Mathlib 4.33.0; version 0.4.2 used 4.24.0.
- The library has about 720 modules, down from about 1,400. The files that went were unused
  by the rest of the library, or repeated another file.
- Many definitions were renamed so that the name says what they hold, and definitions that did not
  match their subject were corrected. Few of the old names remain as aliases.
- The small folders directly under `ComputationalPaths/` are grouped by subject. Imports change;
  names of declarations and namespaces do not:

  | Old folders | New folder |
  |---|---|
  | `Birational`, `Crystalline`, `Deformation`, `Descent`, `Etale`, `GIT`, `Hodge`, `Intersection`, `Log`, `Moduli`, `Motivic`, `MotivicCohomology`, `Perfectoid`, `Prismatic`, `Sheaf`, `SheafCohomology` | `AlgebraicGeometry` |
  | `Floer`, `NCG`, `Tropical`, `TropicalGeometry` | `Geometry` |
  | the modules `InfinityCategoryNerves`, `InfinityCategoryPaths`, `TwoCategoryInstances` | `HigherCategory` |
  | `Chromatic`, `Factorization`, `Homological`, `Localization`, `OperadicAlgebra`, `Simplicial`, `SpectralSequence`, `Stable`, `TFT` | `HomotopyTheory` |
  | `CategoricalLogic`, `CwF`, `Synthetic`, `Topos` | `Logic` |
  | `Arithmetic`, `Padic` | `NumberTheory` |
  | `Categorification`, `Cluster`, `GeometricSatake`, `KacMoody`, `LieAlgebra`, `Quantum`, `RepStability`, `VertexAlgebra` | `RepresentationTheory` |

- Files whose names ended in "Deep" are named after what they contain. Names of declarations and
  namespaces do not change. `Path/CompPath/SuspensionDeep` keeps its name, because the
  Seifert-van Kampen paper refers to it.

  | Old file | New name |
  |---|---|
  | `CwF/CwFDeep` | `TypeFamilies`, now in `Logic/CwF` |
  | `Path/Algebra/AlgebraicTheoriesDeep` | `AlgebraicTheories` |
  | `Path/Algebra/CloneTheoryDeep` | `CloneTheory` |
  | `Path/Algebra/DerivativesDeep` | `DataTypeDerivatives` |
  | `Path/Algebra/DerivedCategoriesDeep` | `IntegerTableComplexes` |
  | `Path/Algebra/DescentDeep` | `FamilyDescent` |
  | `Path/Algebra/DomainTheoryDeep` | `DomainTheory` |
  | `Path/Algebra/EquationalLogicDeep` | `EquationalLogic` |
  | `Path/Algebra/GaloisConnectionDeep` | `GaloisConnections` |
  | `Path/Algebra/GaloisDeep` | `GaloisCorrespondence` |
  | `Path/Algebra/GarsidesDeep` | `PositiveBraidWords` |
  | `Path/Algebra/LocaleTheoryDeep` | `FramesAndNuclei` |
  | `Path/Algebra/ModalLogicDeep` | `ModalLogic` |
  | `Path/Algebra/ModularLatticeDeep` | `Lattices` |
  | `Path/Algebra/PetriNetRewritingDeep` | `PetriNets` |
  | `Path/Algebra/ProcessAlgebraDeep` | `ProcessAlgebra` |
  | `Path/Algebra/QuantumPathsDeep` | `QuantumCircuits` |
  | `Path/Algebra/SeparationLogicDeep` | `SeparationLogic` |
  | `Path/Algebra/TypeTheorySyntaxDeep` | `SimplyTypedLambdaCalculus` |
  | `Path/Algebra/UnificationDeep` | `Unification` |
  | `Path/Basic/ContextDeep` | `ContextShapes` |
  | `Path/Category/CoalgebraPathDeep` | `Coalgebras` |
  | `Path/Category/FiberedCategoryDeep` | `FiberedCategories` |
  | `Path/Category/InfinityCategDeep` | `QuasiCategories` |
  | `Path/Category/MonoidalCoherenceDeep` | `MonoidalWords` |
  | `Path/Category/SymmetricMonoidalDeep` | `SymmetricMonoidalPaths` |
  | `Path/Geometry/DerivedAlgGeomDeep` | `RingTermRewriting` |
  | `Path/HoTT/HITDeep` | `HigherInductiveQuotients` |
  | `Path/HoTT/TransportDeep` | `TransportLaws` |
  | `Path/Homotopy/CoveringDeep` | `GraphCoverings` |
  | `Path/OmegaGroupoid/CoherencePathsDeep` | `MonoidalCoherenceLaws` |
  | `Path/Rewriting/NominalRewriteDeep` | `NominalTerms` |

- `Path/OmegaGroupoid`, `Path/OmegaGroupoid/GlobularPasting`, `Path/CompPath/PushoutPaths` and
  `Path/Topology/FiniteTorusWinding` are split into parts. Importing the old module still gives
  all of it.

### Checks

- `ComputationalPaths/MainResults.lean` lists the main theorems with their axioms, and the build
  checks the list. Another check finds any declaration that uses more than Lean's three axioms.
- Every module has a description, every public definition a docstring, and every file, link and Lean
  name in the documentation exists. CI checks all three.

## 0.4.2, August 3, 2026

The version that the Seifert-van Kampen paper cites, archived at
[doi:10.5281/zenodo.21779801](https://doi.org/10.5281/zenodo.21779801).
