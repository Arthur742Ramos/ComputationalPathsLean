# ComputationalPathsLean Architecture

This document summarizes the current architecture of the `ComputationalPathsLean` codebase, with emphasis on `ComputationalPaths/Path/` and the core exports in `ComputationalPaths/Basic.lean`.

## 1. Entry points and import hubs

- `ComputationalPaths.lean` is the library root import hub.
  - It imports `ComputationalPaths.Basic`, `ComputationalPaths.Path`, and the subject folders listed in section 3.
- `ComputationalPaths/MainResults.lean` names the principal theorems and records their axioms.
- `ComputationalPaths/Basic.lean` provides the compact "core exports" surface:
  - `Path.Basic`, rewrite core (`Step`, `Rw`, `RwEq`, `Quot`), and `Path.Groupoid`.
- `ComputationalPaths/Path.lean` is the large umbrella for the computational-path stack.
  - It imports foundational modules, rewrite infrastructure, homotopy/fundamental-group developments, computational space modules (`CompPath`), omega-groupoid modules, and large Algebra/Topology/Category/Logic ecosystems.

## 2. Layered architecture inside `ComputationalPaths/Path`

### Layer A: Core path representation (`Path/Basic`)

Primary file: `ComputationalPaths/Path/Basic/Core.lean`.

- `Step (A)` is an elementary equality witness with fields `src`, `tgt`, `proof`.
- `Path a b` is a structure:
  - `steps : List (Step A)` (trace metadata),
  - `proof : a = b` (semantic equality witness).
- Core operations:
  - `Path.refl`, `Path.trans`, `Path.symm`,
  - congruence/transport combinators (`congrArg`, `cast`, product/sigma maps in related files).

Supporting umbrellas:
- `Path/Basic.lean` re-exports core/context/congruence/globular/UIP/path algebra/higher paths.

### Layer B: Rewrite system (`Path/Rewrite`)

Key modules:
- `Rewrite/Step.lean`: single-step rewrite relation with categorized rules (basic path algebra, products, sigma, sums, functions, transport, contexts, structural completion rules).
- `Rewrite/Rw.lean`: reflexive-transitive closure.
- `Rewrite/RwEq.lean`: symmetric reflexive-transitive closure (`RwEq`).
- `Rewrite/Normalization.lean`: a proof-erasing normalization invariant.  Equal
  outputs characterize `RwEq` only relative to a separately supplied complete
  step system; the bare function is not the definition of `RwEq`.
- `Rewrite/Quot.lean`: quotient machinery:
  - `rwEqSetoid`,
  - `PathRwQuot A a b`,
  - quotient-level composition/inverse laws.
- `Rewrite/LNDEQ.lean`: rule tags and soundness/completeness packaging for named LND_EQ rules.
- `Rewrite/PathTactic.lean`: automation (`path_simp`, `path_normalize` and `path_auto` run a normalizer built on the rewrite lemmas; `path_trans` and the congruence helpers apply single lemmas).

### Layer C: Homotopy/groupoid interfaces

Key modules:
- `Path/Groupoid.lean`: weak category/groupoid structures from computational paths.
- `Path/Homotopy/Loops.lean`: `LoopSpace`, `LoopQuot`, loop algebra on quotients.
- `Path/Homotopy/FundamentalGroup.lean`: notation and API for `π₁(A, a)`.
- `Path/Homotopy/FundamentalGroupoid.lean`: explicit `FundamentalGroupoid` and links to `π₁`.
- `Path/Homotopy/TwoComplex/`: derivations over a 2-complex, that is, how groupoid laws and cells identify two base paths. `derivEq_iff_uses` and `exists_uses_iff` in `Exact.lean` describe them by counts of cells at places, and `piTwoEquiv` computes the second homotopy group. `Aspherical.lean` has a criterion for any two derivations of an equality to be equal, and `Surfaces.lean` applies it to the presentations of compact surfaces. Uses of the groupoid laws alone count as equal by definition (`Deriv.law`). The base paths are those of `Path/TypeTheory/TypedPath/`.
- `Path/OmegaGroupoid.lean`: derivation tower up to dimension five, with its coherence cells. It imports the parts `Derivation` to `DerivationTower` in `Path/OmegaGroupoid/`.
- `Path/OmegaGroupoid/NativeWeakOmegaGroupoid.lean`: the weak omega-groupoid in all dimensions, as an algebra for a normalized contractible globular operad. `TowerComparison.lean` maps the derivation tower to it.

### Layer D: Computational space constructions (`Path/CompPath`)

Representative modules:
- `CompPath/CirclePresented.lean`, `CompPath/TorusPresented.lean` and
  `CompPath/PresentedSeifertVanKampen.lean`: fundamental groups computed from
  generators, relators and the groupoid laws
- `CompPath/CircleCompPath.lean` and `CompPath/CircleStep.lean`
- `CompPath/Torus.lean` and `CompPath/TorusStep.lean`
- `CompPath/SphereCompPath.lean`
- `CompPath/PushoutCompPath.lean`, `CompPath/PushoutPaths.lean`
- `CompPath/FigureEight.lean`, `CompPath/BouquetN.lean`

These modules include both genuine `PathRwQuot` constructions and synthetic
encode/decode presentations.  In particular, `circlePiOne` and `torusPiOne`
are legacy names for winding-expression quotients, not the genuine loop
quotients of the current one-constructor `Circle` and product `Torus`.

`Path/TypeTheory/MetadataRepair.lean` audits this boundary formally: the genuine
circle and torus loop quotients are contractible, the synthetic winding
quotients are noncontractible, and no `SimpleEquiv` bridge exists.

`Path/TypeTheory/TypedPath/` is a separate typed calculus of path terms with
products and functions over an arbitrary graph, where `PathEq` is not total.
`embed_eq_iff` and `embed_full` prove that its closed paths between base points
are the base paths up to the groupoid laws. `embedR_eq_iff` and `embedR_full`
prove the same over a groupoid presented by generators and relations, with
`PathEqR` for `PathEq`; the first gives `embed_eq_iff` as the case with no
relations. `Torus.lean` is an example, a presented torus and not the Lean type
`Torus`: its closed typed loops up to `PathEqR` are pairs of integers.
`Open.lean` treats terms with free variables. `openEquiv` proves that the path
terms from `a` to `b` up to `PathEqR`, in any context and at any type, are the
normal terms whose constants are arrows of the presented groupoid, with sources
the normal form of `a` and targets the normal form of `b`. Here "normal" means
fixed by `Tm.nf`, which picks one term from each conversion class; that it
contains no redex is not proved. Between two vertices these are still the base
paths (`embedR_full_open`), but not at every open point: a function variable
applied to a vertex computes to no vertex (`apply_variable_not_embedded`).
`PathEq.coherence` proves that any two beta-eta computations between the same
points are equal. It follows from two triangle rules, `pair_triangle` and
`lam_triangle`, and the naturality rules, and `Independence.lean` shows that
neither triangle follows from the other rules. These are statements about
`PathEq` and `PathEqR`, not about `RwEq` or `PathRwQuot`.

`Path/TypeTheory/DependentPath/` is a separate dependent type theory over the same
data: a graph, relations between base paths, and families of points that the edges
carry along. It has dependent pairs, identity types and path induction `J` for
every type of the calculus, and dependent functions with extensionality if the
families have `Functions`. There is no equality judgment for points or types.
Each computation rule is a term of identity type, so a type changes only by an
explicit transport. `Soundness.lean` proves that every derivable judgment holds in
a groupoid model. `connected_quote_iff` concludes that two base paths are
connected by a closed term exactly when the presented groupoid identifies them, so
`J` holds and distinct loops stay distinct. `transport_connected_iff` and
`pair_connected_iff` say the same for points of families. `Examples.lean` has a
two-point family over the circle that the loop swaps.

Limits. `J` applies to types of the calculus and not to Lean predicates on its
paths (`no_unrestricted_elimination`). The families are sets with an action, so
they have no loops of their own. The first projection of the pair of the
projections of `s` computes to the first projection of `s` by `fstBeta` and also
by `pairEta`. The rule `Derivable.triangle` relates the two, and a calculus has it
if its families have `Triangle`. It is off by default. The rule applies to one term, the
pair `(x, y)` of the two components, and `TriangleAll.lean` proves the triangle for every term in
`x` and `y` from it. A rule for every term would add paths between paths that come from no relation
(`TriangleLoops.lean`), so it is only an option, `TriangleAll`. Without the triangle rule
`etaLoop_not_connected` gives a new loop at every vertex. With it, and
without dependent functions and universe, `exists_connected_quote` proves that every
closed path between vertices is connected to a base path. The proof assigns to each closed term the vertices that
its components of base type reach, together with the paths to them (`Witness.lean`
to `GluingSound.lean`). For a family it says that each closed point is connected to
the transport of a given point along a base path (`exists_connected_transport`).
`familyEquivClosed` lists the closed points up to connection. They can be more than
the given points: `coverEquivClosed` gets the universal cover from one given point.
All this is about the empty context.

Paths between paths are not unique. The groupoid model cannot see this, so
`ChainModel.lean` has a second model: a type is an additive map that sends a value to its
boundary, and a relation has a weight in an abelian group. A relation between a path and
itself gives a path between paths whose integer powers are all different
(`intEmbedding_injective`). That the paths of the relations generate all paths between base
paths is proved below, by giving values to all terms.

These weights forget at which place a relation is used. `CoefficientModel.lean` and
`CoefficientSound.lean` have a third model, whose coefficients are moved by the loops of the base.
With it `DerivationsApart.lean` compares the calculus with the derivations over a 2-complex
(`Path/Homotopy/TwoComplex/`). Every closed path between two base paths has a derivation, which is
determined by how often each cell is used at each place (`TwoPath.toHom₂`). If no two cells have the
same sides, every derivation occurs (`TwoPath.toHom₂_surjective`). This is also for calculi without
functions, universe and the rule for sets. In every calculus of this kind equal derivations have
connected terms (`connected_of_derivEq`). For this `PathCells.lean` has explicit terms for the
groupoid laws, and `PathBicategory.lean` shows that the points of a type, their paths and the paths
between these form a bicategory in which every arrow has an inverse. Such a bicategory respects
the equality of derivations (`Path/Homotopy/TwoComplex/Coherence.lean`). So whether
`TwoPath.toHom₂` is injective is the question if every closed path between two base paths is
connected to the term of a derivation. The answer is no if the triangle rule has a term for every
`h` (`toHom₂_not_injective`). Otherwise it is yes, for pairs with the triangle rule and without
functions, universe and the rule for sets. The proof has four steps.

The first step is `PointData.lean`. The data of a point of the base are the
vertices with a path from the point to them, and an arrow between two data is a base path with a
path between paths, up to derivations. These arrows detect whether a closed path between two base
paths comes from a derivation (`World.Data.ofPath_eq_iff`). Path induction holds for data:
restriction to the start of a path is an equivalence of groupoids
(`World.Data.res_base_isEquivalence`).

The second step gives values to the terms of every type (`Codes.lean`); the universe is described
below. The value of a point of the base is a family of data of it, one for each of several corners,
with compatible arrows between them. The data are taken in all later worlds at once, so that they
commute strictly with restriction (`Systems.lean`, `Sections.lean`, `BaseData.lean`). The value of a
pair is a pair of values. The value of a path is a value of its end with twice as many corners.
Types have codes, which remember the values of the terms in them. For every code, values that agree
on a common part glue, a value on one side extends to both sides, and a value lifts along a path in
exactly one way (`CodeLemmas.lean`: `Code.Good.glue`, `Code.Good.ext`, `Code.Good.lift`,
`Code.Good.lift_unique`).

The third step gives values to the terms, rule by rule. Path induction and its computation rule are
done (`InductionValue.lean`): both have exactly one value, right for its type and stable under
restriction. Pairs and their two computation rules are done as well (`PairValue.lean`). One
recursion then gives every term a value (`TermValue.lean`), and these values commute with
substitution (`TermSubst.lean`). The rules for types, variables, path induction, pairs and their
computation rules respect the values (`TermSound.lean`), and so do the operations on paths built
from them (`SoundRules.lean`). The value of the eta step is the one for which the triangle rule
holds; it exists, is unique, and both rules respect the values (`EtaValue.lean`, `EtaSound.lean`).

The value of a function is a relation between arguments, at all later stages, and values. The value
of `lam` at an argument is the value of the body, moved back along the computation rule
(`FunctionValue.lean`), and the rules of functions respect the values (`FunctionSound.lean`).
Extensionality needs the value rule. At each argument there is then exactly one link that fits the
given path there (`EndLinks.lean`, `ExtLink.lean`). These links commute with restriction, so they
form one value, and both rules respect the values (`ExtSound.lean`).

The fourth step is about paths of the base. The value of a path from `a` to `b` is read as a link
from the value of `a` to the value of `b`, pulled back along the path (`PullValue.lean`,
`PathReading.lean`), and it can be recovered from this reading. Two links that depend on a path are
equal if they are equal at `refl` (`ValueInduction.lean`). By this rule a path between two paths
changes the reading by its own link (`Values.read_cell`). The value of an edge is chosen such that
its reading is the arrow of the edge, and then the reading of every base path is its arrow
(`Values.read_quote`, `ConstantSound.lean`).

So all rules respect the values (`Derivable.valued`), and the cells generate all closed paths
between two base paths (`GeneratedPaths.lean`: `exists_connected_derivTerm`), with dependent
functions or without them. If no two cells have the same sides, these closed paths are exactly the
derivations up to the laws of a 2-groupoid (`twoPathEquiv` without functions, `hom₂EquivTwoPath` in
general). If the complex is aspherical, they are unique (`connected_of_aspherical`).

The triangle rule is needed for this (`NoTriangle.lean`). Without it there is a new loop at every
point of the base, so the loop is natural, and naturality at the loop itself gives a closed path
between paths that exchanges two copies of the loop (`crossing`). The model in abelian groups gives
it a weight (`Weight.slide`, `ChainModel.lean`), while derivations from cells without a weight weigh
nothing. So among the calculi without functions, universe and the rule for sets, exactly those with
the triangle rule and without `TriangleAll` have this property (`cells_generate_iff`).

With functions a value rule for extensionality is needed as well (`PlotExact.lean`:
`cells_generate_iff_coherent`, for calculi without `TriangleAll`). The model in abelian groups has no
functions, so this uses another one (`PlotValues.lean` to `PlotSound.lean`). A type is a set with a
notion of continuous family over a topological space, a path is a continuous family over the unit
interval, and values are carried along paths of environments (`Plot.Fib`). The base is the infinite
complex projective space, one point for all vertices. In a calculus without the value rule the path
that extensionality gives may be multiplied with a square that covers a projective line once. This
square can not be contracted (`Plot.turnAt_not_contractible`), and derivations do not see it
(`Plot.eval_changed`).

With a universe the cells do not generate all paths between paths (`UniverseLoops.lean`:
`not_cells_generate_of_universe`), so far proved for calculi without functions and the rule for sets.
Going from the points of a type to the elements of its code and back has one step in each
direction, `unpackPack` and `packUnpack`. So `unpack (pack (unpack x))` becomes `unpack x` in two
ways, which only the optional rule `Derivable.codeTriangle` compares. A model in abelian groups shows that they differ
(`ShapeModel.lean`). There the differential of a type may depend on the points of the universe, so a
point has a shape besides its value, and the step `packUnpack` weighs any chosen element. A
calculus has the rule if its families have `CodeTriangle`. The groupoid model and the
witnesses below satisfy it, so it merges no paths of the base and adds no loops (`coherent_iff`). Like the triangle rule for pairs it is about the chosen step
(`UniverseTriangle.lean`): `packUnpack` can be corrected so that it satisfies the rule, in every
calculus with a universe (`Connected.packCorrected_triangle`).

With that rule the cells generate all paths between base paths again (`UniversePaths.lean`:
`Families.Generating.exists_derivTerm`), with or without functions and numbers, and without
functions the rule is exactly what a universe needs (`UniverseExact.lean`). The triangle rule for
pairs stays needed with a universe: the model of `ShapeModel.lean` also has weights for the eta
step, and the exchange of two copies of the new loop has a weight there (`ShapeCrossing.lean`). So
without functions the exact condition is known (`cells_generate_iff_of_not_functions`). With
functions and a universe together it is known too (`Corner/Exact.lean`:
`cells_generate_iff_generating`), by the model described below.

There are two forms of the value rule. `Derivable.fnExtBeta` gives the values of the path that
extensionality makes from any family. The simple rule `Derivable.fnExtRefl` says only that
extensionality of the trivial family is the trivial path. Each of them alone is enough, for the paths
between vertices and for the paths between paths. For the simple rule the proof makes a path like
`fnExtBeta` from it, by induction on a function with a family of paths (`HomotopyInduction.lean`,
`ValueRulePath.lean`). Up to paths there is exactly one that agrees with the simple rule at the trivial
family, so the value of extensionality can be defined with it (`IdentityMoves.lean`, `ExtLink.lean`,
`ExtReflSound.lean`). A calculus with both rules and no law between them has two paths from
extensionality of the trivial family to the trivial path. They make a closed path that no derivation
gives (`Corner/BothRules.lean`, `bothRules_not_derivation`), so without a law the exact condition is
one value rule and not two (`cells_generate_iff_one_value_rule`). The law
`Derivable.fnExtReflTriangle` says that the two paths are connected (option `ExtReflTriangle`). It is
needed and enough for a calculus with both rules (`cells_generate_iff_extReflTriangle`). In the model
with functions and a universe both paths are the same path up to compositions with trivial ones, and
`Corner/ValueRulesCell.lean` has the path between them (`Corner/SoundValueRules.lean`).

Some calculi also have an expansion path for extensionality: every path `p` between functions is
connected with the path that extensionality makes from the values of `p` (`Derivable.fnExtEta`, if the
families have `ExtEta`). This step has a value at each argument, and the value rule gives another path
between the same sides. If no law relates the two, they make a closed path from `refl v` to itself
(`Plot.expansionLoop` in `Corner/ExpansionLoop.lean`) that no derivation gives
(`expansionLoop_not_derivation`). The law `Derivable.fnExtTriangle` says that the two agree. With it the
cells generate all these paths again, so it is needed and enough (`cells_generate_iff_extTriangle`).
The proof that the values fit the expansion path is in `ExtEtaSound.lean`, and in the model with
functions and a universe in `Corner/ExtEta.lean` and `Corner/SoundExtEta.lean`.

The triangle rule for pairs depends on the way pairs are given. The calculus above has two projections,
two computation paths and a separate eta path, and the rule relates them. Pairs can also have an
elimination rule with one computation path, `split` and `splitBeta`, and no projections. The judgement
`SplitOnly.Derivable` (`SplitOnly.lean`) has these rules. It uses the same syntax, and all its
judgements are about expressions without projections (`Exp.NoProj`). There no rule for pairs is needed
(`PairElimination.lean`, `Corner/PairElimination.lean`): the conditions that stay are those for functions
and a universe. The proof compares the two calculi.

1. The calculus with projections may have `split` and `splitBeta` too (`Families.Split`). Their value in
   each model is that of the elimination rule that the projections give (`SplitTerms.lean`,
   `PairRules.lean`), so the results on this calculus hold with them.
2. The elimination rule gives projections, their computations, the eta path and the path of the
   triangle rule (`SplitProjections.lean`, `SplitProjectionsTyping.lean`). `Exp.unproj` replaces the
   projections by these terms and keeps every judgement (`Unproj.lean`, `UnprojTyping.lean`,
   `UnprojNoProj.lean`).
3. A judgement about expressions without projections holds in one calculus if and only if it holds in
   the other (`SplitOnly.Derivable.of_noProj`). So two closed terms without projections are connected
   in both or in neither (`SplitOnly.connected_iff`), and the theorems carry over.

The options `Triangle`, `TriangleAll` and `Split` say nothing about `SplitOnly.Derivable`, and
`SplitOptions.lean` shows that they can be changed there.

The folder `Printed/` compares this with a published theory. `Printed/Syntax.lean` and
`Printed/Typing.lean` have the rules of propositional type theory as Spadetto prints them
(arXiv:2303.05623, Figures 3, 5, 7 and 9), with atomic terms and paths from a graph. Path induction has
two free ends there, the second projection is compared with a component that is transported back,
the eta step for pairs and the expansion path for extensionality go to the expanded term, and the
value rule of extensionality is one path between two families. All these rules can be defined in the
calculus above (`Printed/Terms.lean`), so a translation keeps every judgement
(`Printed/Translation.lean`, `Printed.Derivable.tr`). A closed path that is not connected to a trivial
one after the translation is not connected to it before. This gives a loop at an atomic term for pairs
with projections (`Printed.etaLoop_not_connected`), and a path from `refl v` to itself for both forms
of pairs (`Printed.expansionLoop_not_connected`). The translation goes one way only, so it does not show
that the printed rules with the elimination rule for pairs have no loop at an atomic term. The
conservativity theorem of that paper is about types built from atomic types that are provably sets,
and here the atomic type is not required to be a set.

With the rule for sets the cells always generate these paths
(`cells_generate_iff_sets_or_generating`).

The proof extends the values above. A point of the universe has as value, at each corner, a set that
depends on the later worlds and their paths, with bijections between the corners
(`UniverseSets.lean`, `UniverseCorners.lean`), and an element has a value in each of these sets. Such
values lift along paths like the others (`UniverseSteps.lean`). In a type with a code every link is
constant (`UniverseRigid.lean`), so its values form such a set, which is the value of the code
(`UniverseMeaning.lean`, `UniverseCoded.lean`). The triangle rule is used for the step `packUnpack`
(`UniverseRound.lean`). The value of the path that univalence makes from a function `f` is the only
link in the universe along which transport is given by the values of `f`; it exists because
restriction along `f` is an equivalence (`UniverseArrows.lean`, `UniverseUaValue.lean`). All rules
for the universe respect the values (`UniverseSound.lean`, `UniverseUaSound.lean`).

Both rules are about the chosen steps of the calculus (`EtaCorrected.lean`, `ExtCorrected.lean`). For
pairs, the eta step of the pair of the projections reversed, then the beta steps, then the eta step
satisfies the triangle rule in every calculus (`Connected.etaCorrected_triangle`), and the rule holds
for the original eta step exactly when the eta step of a pair `(a, b)` is the path of its two beta
steps (`triangle_iff_pairEta`). For functions, `fnExt` of the trivial family reversed, then `fnExt h`
sends the trivial family to `refl` and the values of a path to that path
(`Connected.extCorrected_values`). It has the values `h` exactly when some path has them
(`extCorrected_hasValues_iff`). So the value rule is equivalent to two conditions: `fnExt` of the
trivial family is `refl`, and every family of paths between values comes from a path (`extBeta_iff`).
The second condition holds in every calculus with functions (`World.exists_hasValues` in
`ValueRuleEnough.lean`), so the value rule holds exactly when `fnExt` of the trivial family is `refl`
(`extBeta_iff_refl`). When the computation rules are equations this is a theorem of Voevodsky,
written up by Lumsdaine: a family of paths from `f` is a function into pairs, and first components
give `f` back. Here they give `f` back only up to beta steps under a `λ`. The proof uses that
argument for the value at one point `z`, where the ends are compared by induction on the loop at `z`
(`ValueRuleLoops.lean`), and then takes the value at `z` of the loop for `z`, for all `z` together
(`ValueRuleDiagonal.lean`).

The argument needs the dependent functions of the calculus in all contexts. For function spaces between
single objects the second condition can fail, as an example outside the calculus shows.
`PathCategory.lean` states path categories and the weak, ordinary and strong homotopy exponentials
of den Besten (arXiv:2010.14313). `TorsionGroupoids.lean` proves that small groupoids whose loops
commute and have finite order are a path category, with isofibrations and equivalences. There every
two objects have an ordinary homotopy exponential (`evaluate_isExponential` in `AllExponentials.lean`):
the functors, with those isomorphisms that differ from a chosen one by a loop of finite order. The
numbers and the roots of unity have no strong one (`not_isStrongExponential` in `WeakExponential.lean`):
a loop of a groupoid with this property has a finite order, and the family of its values has a common
one.

With all ordinary homotopy Pi-types it can't fail, in any path category (`IsPi.isStrongPi` in
`OrdinaryPiStrong.lean`). `PathCategoryLifting.lean` proves the lifting properties of a path category.
`PathCategoryCells.lean` defines a cell as a homotopy in the fibres of a fibration, up to homotopy over
the end points. It proves that cells form groupoids on which maps act. A cell is a class of maps into a
space of paths, so restriction is composition, and no cell is moved along an equation between its end
points. `HomotopyPi.lean` has the three kinds of homotopy Pi-types. The proof has the same three steps
as the one for the calculus: a loop with the right value at one point (`PiLoops.lean`, `PiLoopAt.lean`),
a loop of a constant function whose values are these loops (`PiConstantLoop.lean`), and the diagonal
(`OrdinaryPiStrong.lean`). `PiExponentials.lean` applies the result to functions between two objects.

Function spaces over every object are enough (`IsSliceExponential.isStrongSliceExponential` in
`SliceExponentialsStrong.lean`): the hypothesis is an ordinary homotopy exponential, in the slice over
`I`, for every two fibrations into the same object `I` (`SliceExponentials.lean`). These are the Pi-types
of constant families. The second and the third step need no other ones. `ExponentialLoopAt.lean` replaces
the first step: there the end point of a path may move along a loop, and a second loop removes the error
that this makes. `isPi_of_fibrations` proves that a homotopy Pi-type may be tested on fibrations only.

Two consequences of all ordinary homotopy Pi-types have their own files. `PiFaithful.lean` proves that
homotopies with equal values are equal, so taking values is a bijection on homotopies.
`PiComposites.lean` makes the Pi-type of a composite in two steps, and applies this to exponentials.

Three files complete the picture. Small groupoids with isofibrations and equivalences are a path category
with all these Pi-types: the groupoids of sections (`SmallGroupoids.lean`). The groupoids whose loops
commute and have finite order lack one that can be named, the product of the constant family of the
roots of unity over the paths from the point (`MissingPi.lean`). `StrongChoices.lean` proves that whether
an exponential or a Pi-type is strong does not depend on the path objects used to state it.

The same model over another space shows that functions do not identify derivations
(`PlotApart.lean`). Fix a vertex `v`. A point of the space is a function from the interval into the
group of loops at `v` and a point of a projective line at each place of a cell, all up to the action
of the group (`PlotSteps.lean`, `PlotCover.lean`). A base path becomes the loop that it gives with
chosen arrows to its ends, and a cell becomes a square that covers the line once at the place of the
cell (`PlotCells.lean`). How often a square covers the line at each place can be read off any lift
(`PlotDegree.lean`, `PlotCount.lean`), does not change along a path, and follows the operations on
derivations. So connected terms come from derivations with the same uses of the cells, and these are
equal (`derivEq_of_same₂`). The condition is that no two cells have the same sides, and it is exact
(`derivations_apart_iff`). Together with `exists_connected_derivTerm` the closed paths between two
base paths are exactly the derivations, with functions or without (`hom₂EquivTwoPath`). So each has a
count of the cells it uses at each place, and two of them are connected exactly when their counts are
equal (`CellCounts.lean`: `connected_iff_cellCount`, with a universe and numbers too, by the model
described next). Without functions, a universe and numbers the count can be read off the term by
`cellUses`. With numbers or a universe that formula fails (`exists_cellUses_ne_of_numbers`,
`exists_cellUses_ne_of_universe`). `TwoWays.lean` is the smallest example: the two
ways to simplify `a · a · a` to `a` over the projective plane, with a count of one at the start and a
count of one after `a`.

With functions and a universe together neither model works: the types of the first are groups or sets,
and the space of all types is not one of them. The folder `Corner/` has a model with both. A type is
a family over cubes of corners in which every open box has a composite, as in cubical type theory
(`Stages.lean`, `Fm.lean`). The universe is the type of all such small families, and its composites
are types glued along equivalences (`Glue.lean`, `UnivComp.lean`). A map with an inverse gives a line
in the universe (`Univalence.lean`). The value of a term is a relation (`Evaluation.lean`), a term has
at most one value (`EvalUnique.lean`), and all rules hold (`Soundness.lean`: `Corner.sound`). The base
is a space with any given first and second homotopy, so a loop has a holonomy and a path between
loops has an area (`Base.lean`, `Areas.lean`). Areas add up along composites. In a calculus without
one of the triangle and value rules the step in question may add an area, and then one closed
path from `refl v` to itself has an area that no derivation has (`ClosedPaths.lean`, `Exact.lean`:
`cells_generate_iff_generating`). If each cell has its place as its area, the area of a derivation
counts its cells, so different derivations stay apart, exactly if no two cells have the same sides
(`Apart.lean`: `derivations_apart_iff_universe`, `hom₂EquivTwoPathGenerating`).

If the presentation is a graph with a set of pairs of parallel paths, each pair is one cell. Then no
two cells have the same sides, and the theorem needs no condition on the relations
(`RelationPairs.lean`: `derivationsEquivTwoPath`, `exactly_derivations_iff`).

The condition on the sides is no limit on the 2-complexes. `Path/Homotopy/TwoComplex/Named.lean` gives
each cell a name, a further edge, and puts two cells in place of the old one: from its left side to
the name, and from the name to its right side. No two cells have the same sides then (`named_apart`).
In the boundary of a derivation between old paths each name has to cancel, so the two halves are used
equally often at each place, and the derivations are the same as before (`namedEquiv`). So
`hom₂EquivNamed` in `NamedCells.lean` holds for every 2-complex, without a change of the calculus. The
calculus may have functions, a univalent universe and numbers.

These theorems are about closed terms. `OpenTerms.lean` extends them to contexts whose variables are
points of the base, paths between vertices or variables, and points of families (`Generated`). Such a
context is itself a presentation, with a vertex, an edge or a point for each variable (`genGraph`,
`genFamilies`, `genRel`), and its terms are the closed terms over that presentation
(`connected_toGen_iff`, `connected_fromGen_iff`). The proof replaces constants by terms
(`Exp.tr` in `Interpretation.lean`), which keeps every judgement (`Derivable.trStable`), so the
theorems for closed terms carry over (`OpenPaths.lean`: `coherent_iff_open`, `generating_iff_open`,
`ctxDeriv_connected_iff`). Assumptions of this kind make no two base paths equal, also when the
context has no closed instance (`connected_quote_iff_of_generated` in `OpenOldPaths.lean`). Variables
for numbers and functions are different (`OpenLimits.lean`), and variables for paths between paths
are not covered. `OpenPairElimination.lean` has the same theorems for pairs with an elimination rule:
the translation makes no projections (`Exp.NoProj.tr`), so it keeps the judgements of
`SplitOnly.Derivable` too (`SplitOnly.Derivable.trStable`).

The points of a family can have loops as well (`FamilyLoops.lean`). If a relation identifies a
loop with the trivial one and the loop carries a point to itself, the two reasons why transport
gives the point back form a loop at it. This loop is not connected to `refl`
(`liftLoop_not_refl`). Over the disc, whose closed loops are all trivial, a family with one given
point has a different loop for each integer (`disc_family_loops`). The groupoid model reads
families as sets, so it does not see these loops.

The rule `Derivable.isSet` makes paths between paths unique (`SetRule.lean`). A calculus has it
if its families have `Sets`. It says that any two paths between the same points are connected, in
each type with a code (see below), such as a family or an identity type of the base. It adds no
loops and identifies none, also together with all other optional rules
(`Families.coherent_all`). So with the rule the closed terms describe the presented groupoid
completely (`Families.Coherent.presented_groupoid`). It is off by default.

Dependent functions are off by default too. The groupoid model covers them, so the
results of `Conservative.lean` hold with them. `connected_pi_iff` says that the paths
between two functions are the paths between their values at a variable. The rule
`Derivable.fnExtBeta`, which a calculus has if its families have `ExtBeta`, connects the value
at `a` of the path that extensionality makes from `h` with `h a`. Without it
`extLoop_not_connected` gives a new loop at every vertex. With it functions add no loops:
`coherent_iff` says that all closed paths between vertices are base paths exactly when the
calculus has the triangle rule and, if it has functions, one of its two value rules. Whether it has
a universe, natural numbers or an expansion path for extensionality makes no difference.
The closed points of families are the transports of given points here too
(`Families.Coherent.exists_connected_transport`).

The proof (`Worlds.lean` to `WitnessSound.lean`) assigns witnesses to the terms in every context
at once, since a function has values in all larger contexts. The witness of a function is a
partial function from witnesses to witnesses, and the witness of a point `a` of the universe says
which elements of `el a` count. The step that path induction needs is that a witness at the start
of a path extends along the path in exactly one way (`Lifts.all`). Only contexts whose variables
have closed values are used (`LiveWorlds.lean`): in the others there can be a path from `0` to
`1`. The gluing uses no choice. Where a witness is one with some property there is only one, so it can
be described and need not be chosen (`W.desc`). That there is no closed path from `0` to `1` is proved
with the groupoid model, which does use choice. So the gluing allows for such a path, as a second
case in which all data are equal (`Collapsed.lean`). The older proof for calculi without functions
and universe (`Witness.lean` to `GluingSound.lean`, in the namespace `ClosedTerms`) covers less and
does not need the second case. The weights of `ChainModel.lean` cover the calculus without functions and universe only.

A calculus has a universe `univ` if its families have `Universe`. A point `a` of it has
elements `el a`. The types with a point `code A` are families, `el a`, identity types, and
pairs and functions of these (`Exp.HasCode`). The base type and `univ` have no code. The
elements of `code A` and the points of `A` are related by `pack` and `unpack`, whose round
trips are paths. With functions the universe is univalent: a function with an inverse gives a
path `ua`, and transport along it applies the function (`Derivable.uaBeta`). The groupoid
model covers this by reading `univ` as the groupoid of sets and bijections
(`UniverseModel.lean`), so the results of `Conservative.lean` hold here too.

A calculus has natural numbers `nat` if its families have `Numbers`. The two computation rules of
recursion are paths, `Derivable.zeroBeta` and `Derivable.succBeta`, and `nat` has a code in the
universe. `hasNumerals_iff` (`CanonicalNumbers.lean`) says that with a universe every closed
number has a path to a numeral exactly when the calculus is `Coherent`, that is, when
`coherent_iff` gives no new loops. That both rules are needed is shown by changed groupoid models
(`NumeralsNeedRules.lean`): without one of them there is a loop at the code of a type with two
points, and a model may read it as the exchange of the points. That they are enough is part of the
gluing above. The witness of a number is a natural number `k` with a path from the number to the
numeral of `k`. A recursion moves the witness at the numeral along this path
(`WitnessNumbers.lean`), and which path is used does not matter, because every path from a numeral
to itself is trivial in every context (`loop_numeral` in `LoopsAtNumerals.lean`). Without a
universe neither rule is needed (`hasNumerals_of_not_universe` in `NumeralsWithoutUniverse.lean`).
The proof there is much shorter: it gives each type a predicate on its closed terms, by recursion
on the form of the type. Neither proof uses choice, except that the numeral is unique and that both
rules are needed.
If the generators can be listed and the options and relations are decidable, the numeral and the path
to it can be computed (`Families.Coherent.findNumeral` in `FindNumeral.lean`). Typing is decidable
(`TypeChecking.lean`): a term has at most one type, and two types agree only if they are the same
expression, because no computation is silent. So the function searches through all raw terms
(`RawTrees.lean`) for a path from the number to a numeral. This is an algorithm that always ends and
not a practical one.
Numbers change nothing for paths between paths either. The three rules are enough for the cells to
generate all paths between base paths (`Families.Generating.exists_derivTerm`), each of them is
needed (`Families.rules_of_cells_generate`), and different derivations stay apart
(`derivations_apart_iff_universe`). The models in groups and in spaces with plots do not cover
numbers, so the theorems that use only these still assume that there are none. The one in spaces
does not cover the expansion path of extensionality next to its value rule either.

In the values described above, the value of a number is the natural number of its numeral
(`NumberSteps.lean`). A recursion gets its value at the numerals by recursion on `k`: the value of
the other side of the computation path is moved back along it (`Recursion.lean`). At a number `b`
with a path from the numeral of `k`, the value at the numeral is moved along this path. The path
picked in one world need not restrict to the path picked in a later one. So the value is first given
for one path at each corner (`CornerMoves.lean`), and then these values are glued to one without a
choice. This gluing, or descent, holds for the values of every type (`Descent.lean`,
`DescentBase.lean`, `DescentUniverse.lean`, `ChoiceValues.lean`, `DescentCodes.lean`:
`Code.Good.glues`). It uses that all paths from a numeral to `b` are connected, and that so are the
paths between those (`prop_paths` in `LoopsAtNumerals.lean`). The result is right and commutes with
restriction (`NumberValues.lean`), so all rules of numbers respect the values (`NumberSound.lean`).
No rule beyond the computation paths is used.

`transport_codePath` says that a path in the base acts on codes as on the types, and
`codeLoop_not_refl` gives a loop in the universe that is not trivial.

The rules `ua` and `uaBeta` give all of univalence, in every context (`Univalence.lean`).
Two paths between codes are connected exactly when their transports are connected at a variable
(`univ_connected_iff`), every path between codes is connected to some `ua`
(`exists_connected_ua`), and two paths `ua` are connected exactly when their functions are
(`ua_connected_iff`). This needs neither the value rule for extensionality nor `Sets`. The main
step is that the fibres of a function are contractible in at most one way, up to a path
(`ContractibleFibres.lean`). `Inverses.lean` shows that a function has one inverse, up to a path
with the right values, from one of the two rules. The proof of univalence uses no choice.

With `Sets` any two paths between the same paths of codes are connected
(`Connected.univ_two_path`), although `univ` has no code itself.

Limits. The model reads the elements of a code as a set, but only the rule `Derivable.isSet`
says so in the calculus. There is one universe, not a hierarchy.

### Layer E: Extended domain ecosystems

Beyond the core and CompPath layers, `Path.lean` imports broad developments across:
- `Algebra`, `Topology`, `Homotopy`, `Category`, `Logic`, `TypeTheory`, `Rewriting`, and related foundational namespaces.

## 3. Module organization (`ComputationalPaths/Path`)

| Folder | Contents |
|---|---|
| `Basic/` | `Step`, `Path` and their basic operations |
| `Rewrite/` | the rewrite system, its closures, quotients and tactics |
| `Groupoid/`, `OmegaGroupoid/`, `Polygraph/` | groupoid structure, higher cells and polygraphs |
| `Homotopy/`, `CompPath/`, `HIT/` | loop spaces, fundamental groups and space constructions |
| `Algebra/`, `Topology/`, `Category/`, `Logic/`, `Geometry/` | developments in those subjects |
| `TypeTheory/`, `HoTT/`, `Foundations/` | type theory and comparisons with it |
| `Computation/`, `Rewriting/` | computation and term rewriting |

The `.lean` files directly in `Path/` are import hubs and general developments.

The other folders of `ComputationalPaths/` are companion developments, which apply
paths to a subject. Each has an index file of the same name that imports all of it.

| Folder | Contents |
|---|---|
| `AlgebraicGeometry/` | schemes, sheaves and their cohomology, moduli, motives and p-adic geometry |
| `Coherence/` | the pentagon, unit, inverse and interchange laws |
| `Comparison/` | comparisons with homotopy type theory and univalence |
| `Examples/` | worked examples: the circle and the torus |
| `Geometry/` | Floer theory, noncommutative geometry and tropical geometry |
| `HigherCategory/` | 2-categories, bicategories, Gray categories and infinity-categories |
| `HomotopyTheory/` | chain complexes, spectral sequences, simplicial sets, operads, localization and field theories |
| `Logic/` | categorical logic, categories with families, synthetic homotopy theory and toposes |
| `NumberTheory/` | automorphic forms, Galois representations and p-divisible groups |
| `RepresentationTheory/` | Lie algebras and quantum groups, cluster and vertex algebras, and categorification |

## 4. Core architectural types

| Type / structure | Role | Primary module |
|---|---|---|
| `Step` | Elementary rewrite/equality witness | `Path/Basic/Core.lean` |
| `Path a b` | Equality + explicit trace | `Path/Basic/Core.lean` |
| `Rw` | Multi-step rewrite closure | `Path/Rewrite/Rw.lean` |
| `RwEq` | Symmetric rewrite equivalence | `Path/Rewrite/RwEq.lean` |
| `PathRwQuot A a b` | Paths modulo `RwEq` | `Path/Rewrite/Quot.lean` |
| `LoopSpace A a` / `LoopQuot A a` | Raw loops and quotient loops | `Path/Homotopy/Loops.lean` |
| `π₁(A, a)` | Fundamental group notation/API | `Path/Homotopy/FundamentalGroup.lean` |
| `FundamentalGroupoid A` | Multi-basepoint quotient groupoid | `Path/Homotopy/FundamentalGroupoid.lean` |
| `WeakOmegaGroupoid A` | Record of facts about the derivation tower, dimensions up to five | `Path/OmegaGroupoid/DerivationTower.lean` |
| `GlobularWeakCategory` | Weak omega-category as an algebra for a contractible globular operad | `Path/OmegaGroupoid/NativeWeakOmegaGroupoid.lean` |

## 5. Theorem and equivalence landmarks

Representative named results:

| Result | Statement (informal) | Module |
|---|---|---|
| `CirclePresented.OneGenerator.piOneEquivInt` | presented circle: one generator, no relators, group `≃ ℤ` | `CompPath/CirclePresented.lean` |
| `TorusPresented.piOneEquivIntProd` | presented torus: two generators, commutator relator, group `≃ ℤ × ℤ` | `CompPath/TorusPresented.lean` |
| `presentedSeifertVanKampenEquiv` | Seifert–van Kampen for presented loops | `CompPath/PresentedSeifertVanKampen.lean` |
| `figureEightPresentedPiOneEquiv` / `figureEightPresented_noncommutative` | presented figure-eight group is `ℤ * ℤ`, and it is not abelian | `CompPath/PresentedSeifertVanKampen.lean` |
| `Genus2Surface.lift` / `Genus2Surface.loop_a₁_b₁_not_commute` | the genus-2 surface group, presented by `[a₁,b₁][a₂,b₂]`, has its universal property and is not abelian | `CompPath/SeifertVanKampenDerived.lean` |
| `circlePiOneEquivInt` | synthetic circle winding quotient `≃ ℤ` | `CompPath/CircleStep.lean` |
| `torusPiOneEquivIntProd` | synthetic product winding quotient `≃ ℤ × ℤ` | `CompPath/TorusStep.lean` |
| `genuine_circle_piOne_contractible` | current genuine circle `PathRwQuot` is contractible | `TypeTheory/MetadataRepair.lean` |
| `genuine_torus_piOne_contractible` | current genuine torus `PathRwQuot` is contractible | `TypeTheory/MetadataRepair.lean` |
| `no_circle_genuine_synthetic_bridge` / `no_torus_genuine_synthetic_bridge` | no `SimpleEquiv` between the corresponding genuine and synthetic quotients | `TypeTheory/MetadataRepair.lean` |
| `sphere2CompPath_pi1_equiv_unit` | `π₁(S²) ≃ Unit` | `CompPath/SphereCompPath.lean` |
| `hasPushoutSVKEncodeDecode_impossible` / `hasWedgeSVKDecodeBijective_impossible` | the hypotheses of the older `seifertVanKampenEquiv` and `figureEightPiOneEquiv` are false for all types, so those two are vacuous | `CompPath/PushoutSVKInstances.lean` |
| `piOne_eq_hom` | `π₁(A,a)` identified with endomorphisms in `FundamentalGroupoid A` | `Homotopy/FundamentalGroupoid.lean` |
| `compPathOmegaGroupoid` | the record `WeakOmegaGroupoid` for computational paths | `OmegaGroupoid/DerivationTower.lean` |
| `NativeWeakOmega.fullWeakOmegaGroupoid` | computational paths form a weak omega-groupoid in all dimensions | `OmegaGroupoid/NativeWeakOmegaGroupoid.lean` |
| `PalomarOmegaGroupoid.omegaGroupoidCertificate` | the certificate for the derivation tower (up to dimension five) and its RwEq-level presentation: irreducible normal forms, routes fixed by the associator and unitors, and the laws of a bicategory up to 3-cells | `OmegaGroupoid/PalomarStatement.lean` |

## 6. Design summary

- The architectural core is: **`Path` traces + rewrite closure (`RwEq`) + quotient (`PathRwQuot`)**.
- Homotopy-level objects (`LoopQuot`, `π₁`, fundamental groupoid) are defined on top of that quotient.
- Synthetic expression quotients in `CompPath` are useful presentations but
  must not be identified with those homotopy-level objects without a proved
  bridge; for the current circle and torus definitions such an equivalence is
  formally impossible.
- Other space-specific computations are layered in `CompPath`, while large domain expansions (Algebra/Topology/Category/Logic/Homotopy) reuse the same core interfaces.
