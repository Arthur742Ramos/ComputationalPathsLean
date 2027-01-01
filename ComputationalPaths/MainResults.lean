/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Main results

This file names the principal theorems of the library and records the axioms each one uses.
The build checks both: a renamed theorem or a changed list of axioms makes this file fail.

`README.md` states the same results in words, with links to their files. `propext`,
`Classical.choice` and `Quot.sound` are the three axioms of Lean itself. The library declares
none of its own.

The eight theorems of the Palomar certificate are in `Solution.lean`, and
`scripts/check-palomar-associativity.sh` checks their axioms.
-/

namespace ComputationalPaths.MainResults

open Lean Elab Command in
/-- `main_result c uses [a, b]` fails unless `a` and `b` are exactly the axioms that `c`
depends on. -/
local elab "main_result " c:ident " uses " "[" stated:ident,* "]" : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let used ← collectAxioms name
  let stated := stated.getElems.map (·.getId)
  unless used.all stated.contains && stated.all used.contains do
    throwErrorAt c "`{name}` uses the axioms {used.toList}"

/-! ## The rewrite quotient

`RwEq` relates any two paths with the same ends, so the quotient `PathRwQuot` is ambient
equality. The groupoid rules alone do not do this. -/

-- Any two parallel paths are rewrite equivalent.
main_result Path.QuotientPathInduction.rweqAny uses [propext, Quot.sound]

-- The rewrite quotient is ambient equality, on every type.
main_result Path.QuotientPathInduction.pathRwQuotEquivPLiftEq uses [propext, Quot.sound]

-- The groupoid rules alone keep the empty trace and a one-step trace apart.
main_result Path.QuotientPathInduction.groupoid_fragment_not_total uses [propext, Quot.sound]

-- No loop quotient is equivalent to a type that is not contractible.
main_result Path.QuotientPathInduction.no_loop_quotient_equiv_of_not_contractible
    uses [propext, Quot.sound]

-- A pointed type has an unrestricted based eliminator exactly when it is contractible.
main_result Path.MetadataJ.unrestricted_based_elimination_iff_contractible uses []

-- Equality with metadata has such an eliminator exactly when
-- the metadata over reflexivity is contractible.
main_result Path.MetadataJ.metadata_fiber_criterion uses []

/-! ## Rewriting on path expressions

Expressions are syntax, so here rewriting can tell two of them apart. The system consists of
the eight groupoid rules and two cancellation rules, closed under congruence. -/

-- The completed groupoid system terminates.
main_result Path.Rewrite.GroupoidConfluence.cstep_termination
    uses [propext, Classical.choice, Quot.sound]

-- The completed groupoid system is confluent.
main_result Path.Rewrite.GroupoidConfluence.confluence uses [propext]

-- Without the two cancellation rules it is not even locally confluent.
main_result Path.Rewrite.GroupoidTRS.step_not_locally_confluent uses []

/-! ## Fundamental groups of presented spaces

A presentation gives generating loops and relators. Its loops are considered up to the groupoid
laws and the relators. These groups are not `PathRwQuot` loop quotients, which are trivial. -/

-- Circle: one generator and no relators give the group `ℤ`.
main_result Path.CompPath.CirclePresented.OneGenerator.piOneGroupEquivInt uses [propext, Quot.sound]

-- The group of a presented circle is Mathlib's fundamental group of the circle.
main_result Path.CompPath.CircleTopologicalRealization.presentedCircleTopologicalPiOneGroupEquiv
    uses [propext, Classical.choice, Quot.sound]

-- Torus: two generators and their commutator give `ℤ × ℤ`.
main_result Path.CompPath.TorusPresented.piOneGroupEquivIntProd uses [propext, Quot.sound]

-- Klein bottle: `⟨a, b | a b a⁻¹ b⟩` is `ℤ ⋊ ℤ`.
main_result Path.CompPath.KleinBottlePresented.piOneGroupEquiv
    uses [propext, Classical.choice, Quot.sound]

-- Real projective space of dimension at least two: the group has two elements.
main_result Path.CompPath.rpnPiOneEquivZ2 uses [propext, Quot.sound]

-- Seifert–van Kampen for one-vertex presentations.
main_result Path.CompPath.PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv
    uses [propext, Quot.sound]

-- Figure-eight: the free product of two copies of `ℤ`.
main_result Path.CompPath.PresentedSeifertVanKampen.figureEightPresentedPiOneEquiv
    uses [propext, Quot.sound]

-- The figure-eight group is not commutative.
main_result Path.CompPath.PresentedSeifertVanKampen.figureEightPresented_noncommutative
    uses [propext, Quot.sound]

-- The genus-2 surface group is not commutative.
main_result Path.Genus2Surface.loop_a₁_b₁_not_commute uses [propext, Classical.choice, Quot.sound]

-- The geometric realization of a presented groupoid has that groupoid as its fundamental
-- groupoid.
main_result Path.Presented.Realization.topologicalFundamentalGroupoidEquivalence
    uses [propext, Classical.choice, Quot.sound]

/-! ## Paths between paths in a 2-complex

A derivation of `p = q` uses groupoid laws and the cells of the complex.  Derivations are taken up
to the laws of a 2-groupoid. -/

-- Two derivations are equal exactly when they use each cell equally often at each place.
main_result TwoComplex.derivEq_iff_uses uses [propext, Classical.choice, Quot.sound]

-- A count of cells comes from a derivation of `p = q` exactly when its boundary is the difference
-- of the edge counts of `p` and `q`.
main_result TwoComplex.exists_uses_iff uses [propext, Classical.choice, Quot.sound]

-- The second homotopy group is the kernel of the boundary, for every 2-complex.
main_result TwoComplex.piTwoEquiv uses [propext, Classical.choice, Quot.sound]

-- In a bicategory whose arrows have inverses, all uses of the groupoid laws between two base paths
-- have the same 2-cell, and equal derivations have equal 2-cells.
main_result TwoComplex.Reading.law_unique uses [propext, Classical.choice, Quot.sound]
main_result TwoComplex.Reading.deriv_eq uses [propext, Classical.choice, Quot.sound]

-- A criterion for asphericity: each cell has an edge of its own, which it meets once, or twice with
-- a loop of infinite order between the two places.
main_result TwoComplex.aspherical_of_private uses [propext, Classical.choice, Quot.sound]

-- The presentation of a compact surface is aspherical, except for the sphere and the projective
-- plane.
main_result TwoComplex.surface_aspherical_iff uses [propext, Classical.choice, Quot.sound]

-- The second homotopy group of the sphere, and of the projective plane, is `ℤ`.
main_result TwoComplex.spherePiTwo uses [propext, Classical.choice, Quot.sound]
main_result TwoComplex.projectivePlanePiTwo uses [propext, Classical.choice, Quot.sound]

/-! ## Typed paths

A calculus of path terms over a graph, with products and functions. `PathEq` and `PathEqR` are its
own equalities. They are not total, unlike `RwEq`. -/

-- Any two beta-eta computations between the same points are equal.
main_result TypedPath.PathEq.coherence uses [propext, Classical.choice, Quot.sound]

-- The triangle rule for pairs does not follow from the other rules.
main_result TypedPath.pair_triangle_independent uses [propext, Quot.sound]

-- Neither does the triangle rule for functions.
main_result TypedPath.lam_triangle_independent uses [propext, Quot.sound]

-- Closed typed paths between vertices are the arrows of the presented groupoid.
main_result TypedPath.presentedEquivTyped uses [propext, Classical.choice, Quot.sound]

-- The same description in every context and at every type, by normal terms.
main_result TypedPath.openEquiv uses [propext, Classical.choice, Quot.sound]

-- The typed loops of the presented torus are `ℤ × ℤ`.
main_result TypedPath.torusEquiv uses [propext, Classical.choice, Quot.sound]

/-! ## Dependent types over a presented groupoid

Families over the base, dependent pairs and functions, and path induction for every type of the
calculus.
`Connected` says that a closed term of an identity type exists. -/

-- The rules, path induction included, do not identify loops: base paths are connected exactly
-- when they are equal in the presented groupoid.
main_result DependentPath.connected_quote_iff uses [propext, Classical.choice, Quot.sound]

-- Transport carries a point of a family exactly where the edges carry it.
main_result DependentPath.transport_connected_iff uses [propext, Classical.choice, Quot.sound]

-- Paths between pairs in the total space of a family are the base paths that carry the one
-- point to the other.
main_result DependentPath.pair_connected_iff uses [propext, Classical.choice, Quot.sound]

-- Without the triangle rule for pairs the calculus has closed loops that are not base paths:
-- two computations of a projection are not connected.
main_result DependentPath.etaLoop_not_connected uses [propext, Classical.choice, Quot.sound]

-- With that rule and no dependent functions every closed path between vertices is connected to a
-- base path.
main_result DependentPath.exists_connected_quote uses [propext, Quot.sound]

-- So in that calculus the closed paths are exactly the arrows of the presented groupoid.
main_result DependentPath.presentedEquivClosed uses [propext, Classical.choice, Quot.sound]

-- There every closed point of a family is the transport of a given point along a
-- base path.
main_result DependentPath.exists_connected_transport uses [propext, Quot.sound]

-- So the closed points of a family are the given points carried along the presented groupoid.
main_result DependentPath.familyEquivClosed uses [propext, Classical.choice, Quot.sound]

-- Paths between functions exist exactly when there is a path between the values at a variable.
main_result DependentPath.connected_pi_iff uses [propext, Quot.sound]

-- Dependent functions with extensionality add closed loops that are not base paths, if the values
-- of extensionality paths do not compute.
main_result DependentPath.extLoop_not_connected uses [propext, Classical.choice, Quot.sound]

-- With the rule for these values functions add no loops, and a univalent universe does not
-- either: every closed path between vertices is connected to a base path.
main_result DependentPath.Families.Coherent.exists_connected_quote
    uses [propext, Classical.choice, Quot.sound]

-- So there are no new loops exactly when the calculus has the triangle rule for pairs and, if it
-- has functions, the value rule for extensionality.
main_result DependentPath.coherent_iff uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.pairsOnly_iff uses [propext, Classical.choice, Quot.sound]

-- With natural numbers and a universe, every closed number has a path to a numeral exactly when the
-- calculus has the same two rules.
main_result DependentPath.hasNumerals_iff uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.Families.Coherent.existsUnique_numeral
    uses [propext, Classical.choice, Quot.sound]
-- That the two rules are enough does not need choice, and a function finds the numeral and the
-- path, by a search through all raw terms.
main_result DependentPath.Families.Coherent.hasNumerals uses [propext, Quot.sound]
main_result DependentPath.Families.Coherent.findNumeral uses [propext, Quot.sound]
main_result DependentPath.Families.Coherent.connected_iff_value_eq
    uses [propext, Classical.choice, Quot.sound]
-- The function needs a type checker for raw terms, which finds exactly the derivable judgements.
main_result DependentPath.Exp.infer_iff_tm uses [propext, Quot.sound]
-- Without a universe every closed number has a path to a numeral, and neither rule is needed.
main_result DependentPath.hasNumerals_of_not_universe uses [propext, Quot.sound]
main_result DependentPath.hasNumerals_iff_of_numbers uses [propext, Classical.choice, Quot.sound]

-- Transport along the path of codes that a path gives is transport in the type itself.
main_result DependentPath.transport_codePath uses [propext, Quot.sound]

-- The universe has a loop that is not trivial, from the double cover of the circle.
main_result DependentPath.codeLoop_not_refl uses [propext, Classical.choice, Quot.sound]

-- With functions, two paths between codes are connected exactly when their transports are
-- connected at a variable.  No other rule is needed.
main_result DependentPath.univ_connected_iff uses [propext, Quot.sound]

-- Every path between codes comes from a function with an inverse, and two such paths are
-- connected exactly when the functions are.
main_result DependentPath.exists_connected_ua uses [propext, Quot.sound]
main_result DependentPath.ua_connected_iff uses [propext, Quot.sound]

-- Without functions and universe, paths between paths are not unique: a relation between `p` and
-- itself gives a new one, and its integer powers are all different.
main_result DependentPath.rel_not_connected_refl uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.intEmbedding_injective uses [propext, Classical.choice, Quot.sound]

-- The sphere has one closed loop and a path from it to itself for each integer.
main_result DependentPath.sphere_loops_trivial uses [propext, Quot.sound]
main_result DependentPath.sphereWeight_surjective uses [propext, Classical.choice, Quot.sound]

-- Every derivation over a 2-complex occurs as a closed path between paths, and derivations that are
-- not equal are kept apart. No two cells may have the same sides.
main_result DependentPath.TwoPath.toHom₂_surjective uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.derivEq_of_connected uses [propext, Classical.choice, Quot.sound]

-- Equal derivations have connected terms, so in the same calculi the terms of two derivations are
-- connected exactly when the derivations are equal.
main_result DependentPath.connected_of_derivEq uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.connected_iff_derivEq uses [propext, Classical.choice, Quot.sound]

-- The triangle rule for the pair of the two components gives the triangle for every term.
main_result DependentPath.Connected.triangle uses [propext, Quot.sound]

-- With a rule for every term, the trivial loop at a vertex has infinitely many paths to itself,
-- also without relations. Then the relations do not generate all paths between paths.
main_result DependentPath.infinite_twoPath uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.toHom₂_not_injective uses [propext, Classical.choice, Quot.sound]

-- The projective plane has closed paths between paths for every integer.
main_result DependentPath.projectivePlane_surjective uses [propext, Classical.choice, Quot.sound]

-- Points of families can have loops: over the disc, whose closed loops are all trivial, a family
-- with one given point has a different loop for each integer.
main_result DependentPath.liftLoop_not_refl uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.disc_loops_trivial uses [propext, Quot.sound]
main_result DependentPath.disc_family_loops uses [propext, Classical.choice, Quot.sound]

-- With the triangle rule, and without a universe and the rule for sets, the cells generate all
-- closed paths between base paths. The calculus may have functions, if it has one value rule
-- for extensionality. Without functions, if no two cells have the same sides, these paths are exactly
-- the derivations.
main_result DependentPath.exists_connected_derivTerm uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.twoPathEquiv uses [propext, Classical.choice, Quot.sound]

-- Without the triangle rule there are infinitely many closed paths from the trivial loop to itself,
-- also without cells. So among these calculi the cells generate all paths between paths exactly in
-- those with the triangle rule and without a triangle of its own for every term.
main_result DependentPath.infinite_twoPath_of_not_triangle
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff uses [propext, Classical.choice, Quot.sound]

-- With functions, a value rule for extensionality is needed too.
main_result DependentPath.cells_generate_iff_coherent
    uses [propext, Classical.choice, Quot.sound]

-- With a universe they do not generate all paths between paths, if no triangle rule compares
-- the two ways from `unpack (pack (unpack x))` to `unpack x`.  That rule says that `packUnpack` is the
-- good step, and the step can always be corrected to satisfy it.
main_result DependentPath.infinite_twoPath_of_universe
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.not_cells_generate_of_universe
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.codeTriangle_iff_pack uses [propext, Quot.sound]
main_result DependentPath.Connected.packCorrected_triangle uses [propext, Quot.sound]

-- With that triangle rule for the universe they do, with functions or without them.  Without
-- functions the condition is exact: both triangle rules are needed.
main_result DependentPath.Families.Generating.exists_derivTerm
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff_codeTriangle
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff_of_not_functions
    uses [propext, Classical.choice, Quot.sound]

-- With functions and a universe together the condition is exact too, for calculi without a triangle
-- of its own for every term and without the rule for sets. With that rule the cells always
-- generate all these paths. The first result says that each rule is needed, also with numbers.
main_result DependentPath.Families.rules_of_cells_generate
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff_generating
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff_sets_or_generating
    uses [propext, Classical.choice, Quot.sound]

-- For functions one of the two value rules for extensionality is enough, also the simple one, which
-- says that extensionality of the trivial family is trivial. A calculus with both and no law for
-- them has a closed path that no derivation gives. With both, their law is needed and enough.
main_result DependentPath.cells_generate_iff_one_value_rule
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.bothRules_not_derivation
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff_extReflTriangle
    uses [propext, Classical.choice, Quot.sound]

-- With the value rule and an expansion path for extensionality there is a closed path that no
-- derivation gives, unless the calculus has a triangle rule for the two.  That rule is enough.
main_result DependentPath.Plot.expansionLoop_ok uses [propext, Quot.sound]
main_result DependentPath.expansionLoop_not_derivation
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.cells_generate_iff_extTriangle
    uses [propext, Classical.choice, Quot.sound]

-- The triangle rule for pairs is about pairs with projections and a separate eta path.  If pairs
-- have an elimination rule with one computation path instead, no rule for pairs is needed.
main_result DependentPath.Derivable.splitTriangle uses [propext, Quot.sound]
main_result DependentPath.Derivable.unproj uses [propext, Quot.sound]
main_result DependentPath.SplitOnly.connected_iff uses [propext, Quot.sound]
main_result DependentPath.SplitOnly.coherent_iff
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.exists_numeral_iff
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.cells_generate_iff
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.cells_generate_of_not_functions
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.derivations_apart_iff
    uses [propext, Classical.choice, Quot.sound]
-- The same in contexts of points of the base, paths between them and points of families.
main_result DependentPath.SplitOnly.connected_ctxPath_iff
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.coherent_iff_open
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.cells_generate_iff_open
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.SplitOnly.ctxDeriv_connected_iff
    uses [propext, Classical.choice, Quot.sound]

-- The rules of propositional type theory as Spadetto prints them (arXiv 2303.05623).  With pairs
-- given by projections there is a new loop at an atomic term.  For both printed forms of pairs
-- there is a closed path from `refl v` to itself that is not connected to the trivial one.
main_result DependentPath.Printed.Derivable.tr uses [propext, Quot.sound]
main_result DependentPath.Printed.Derivable.etaLoop uses [propext, Quot.sound]
main_result DependentPath.Printed.etaLoop_not_connected
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.Printed.Derivable.expansionLoop uses [propext, Quot.sound]
main_result DependentPath.Printed.expansionLoop_not_connected
    uses [propext, Classical.choice, Quot.sound]

-- When an added constant creates nothing. A constant adds nothing, in any type of the old calculus,
-- exactly when the choices for it are unique up to paths, and the same for a constant with a path
-- that comes with it. A new path between two vertices always adds something. A new point of a family
-- can add something although it creates no path between vertices.
main_result DependentPath.addsNothing_iff uses [propext, Quot.sound]
main_result DependentPath.addsNothing₂_iff uses [propext, Quot.sound]
main_result DependentPath.Contractible.pi_addsNothing uses [propext, Quot.sound]
main_result DependentPath.path_adds uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.point_adds_no_basePath uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.point_adds uses [propext, Classical.choice, Quot.sound]

-- What the two rules say. The eta step of pairs can be corrected to satisfy the triangle rule, and
-- the rule says that the eta step of a pair is the path of its two beta steps. The value rule says
-- that extensionality of the trivial family is trivial, and that every family of paths between
-- the values of two functions comes from a path.
main_result DependentPath.Connected.etaCorrected_triangle uses [propext, Quot.sound]
main_result DependentPath.triangle_iff_pairEta uses [propext, Quot.sound]
main_result DependentPath.extCorrected_hasValues_iff uses [propext, Quot.sound]
main_result DependentPath.extBeta_iff uses [propext, Quot.sound]

-- The second of these always holds, so the value rule says only that extensionality of the trivial
-- family is trivial, and extensionality can always be corrected to satisfy it.
main_result DependentPath.extBeta_iff_refl uses [propext, Quot.sound]
main_result DependentPath.World.HasValues.extCorrected
    uses [propext, Quot.sound]

-- For function spaces between single objects this can fail: a path category in which every two
-- objects have an ordinary homotopy exponential, but some two have no strong one.
main_result PathCategories.value_isExponential uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.evaluate_isExponential uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.not_isStrongExponential uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.all_exponentials_not_strong uses [propext, Classical.choice, Quot.sound]

-- With all dependent function types it can't fail: if a path category has all ordinary homotopy
-- Pi-types, they are strong, and so are its ordinary homotopy exponentials.
main_result PathCategories.IsPi.isStrongPi uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.hasPi_iff_strong uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.IsExponential.isStrongExponential
    uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.not_hasPi_torsionGroupoid uses [propext, Classical.choice, Quot.sound]

-- Ordinary homotopy exponentials of all fibrations into the same object are enough for this.
main_result PathCategories.IsSliceExponential.isStrongSliceExponential
    uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.IsExponential.isStrongExponential_of_slices
    uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.not_hasSliceExponentials_torsionGroupoid
    uses [propext, Classical.choice, Quot.sound]

-- With all ordinary homotopy Pi-types, homotopies between functions are the homotopies between their
-- values, and the Pi-type of a composite family can be made in two steps.
main_result PathCategories.IsPi.valueCell_bijective uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.IsExponential.actCell_bijective
    uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.IsPi.comp uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.IsExponential.isStrongExponential_of_isPi
    uses [propext, Classical.choice, Quot.sound]

-- Homotopy Pi-types may be tested on fibrations only.
main_result PathCategories.isPi_of_fibrations uses [propext, Classical.choice, Quot.sound]

-- One Pi-type that is missing there: the constant family of the roots of unity over the paths from
-- its point.
main_result PathCategories.not_isPi_pathsFrom uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.not_isSliceExponential_pathsFrom
    uses [propext, Classical.choice, Quot.sound]

-- The path category of small groupoids has all ordinary homotopy Pi-types.
main_result PathCategories.SmallGroupoid.hasPi uses [propext, Classical.choice, Quot.sound]

-- Strong homotopy exponentials and Pi-types do not depend on the path objects.
main_result PathCategories.isStrongExponential_iff uses [propext, Classical.choice, Quot.sound]
main_result PathCategories.isStrongPi_iff uses [propext, Classical.choice, Quot.sound]

-- With functions too, the terms of different derivations are not connected, exactly if no two cells
-- have the same sides. Then the closed paths between base paths are the derivations. The last four
-- results are for calculi that may have a univalent universe and numbers as well, and so are the
-- results about names and the example below. If a presentation is a set of pairs of paths, each pair
-- is one cell, and `exactly_derivations_iff` has no condition on the relations.
main_result DependentPath.derivations_apart_iff uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.hom₂EquivTwoPath uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.piTwoEquivTwoPath uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.derivations_apart_iff_universe
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.hom₂EquivTwoPathGenerating
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.exactly_derivations_iff uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.connected_iff_cellCount uses [propext, Classical.choice, Quot.sound]

-- For every 2-complex, also if cells have the same sides: give each cell a name, a further edge.
main_result TwoComplex.named_apart uses []
main_result TwoComplex.namedEquiv uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.hom₂EquivNamed uses [propext, Classical.choice, Quot.sound]

-- An example: over the projective plane the path `a · a · a` becomes `a` in two ways, and the terms
-- of the two are not connected.
main_result DependentPath.TwoWays.cancel_not_connected
    uses [propext, Classical.choice, Quot.sound]

-- With the optional rule that types with a code are sets, the closed terms describe the presented
-- groupoid completely, and paths between paths are unique, also between codes.
main_result DependentPath.Families.Coherent.presented_groupoid
    uses [propext, Classical.choice, Quot.sound]
main_result DependentPath.Connected.univ_two_path uses [propext, Quot.sound]

/-! ## Higher structure -/

-- Paths, rewrites and a coskeletal extension form a weak omega-groupoid in all dimensions.
main_result Path.OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid
    uses [propext, Classical.choice, Quot.sound]

-- All parallel associativity traces are connected by pentagons, interchange and naturality.
main_result Path.PalomarAssociativity.AssocHigher.allParallel uses [propext, Quot.sound]

/-! ## Continuous paths

Here a path is a continuous map from the interval, as in Mathlib. -/

-- Loops in the `n`-torus up to homotopy are `ℤⁿ`, also as a topological group.
main_result Path.GeometricTopology.FiniteTorusWinding.loopQuotContinuousMulEquivIntVector
    uses [propext, Classical.choice, Quot.sound]

-- The fundamental group of the wedge of two circles is free on two generators.
main_result Path.GeometricTopology.RoseFundamentalGroup.freeGroupEquiv
    uses [propext, Classical.choice, Quot.sound]

-- The certified solver for preimages of loop classes under an integer matrix is correct.
main_result Path.GeometricTopology.CertifiedTorusPreimage.Torus.solve_topologically_correct
    uses [propext, Classical.choice, Quot.sound]

-- Every integer matrix has a valid certificate.
main_result Path.GeometricTopology.CertifiedTorusPreimage.exists_valid_certificate
    uses [propext, Classical.choice, Quot.sound]

-- The realization of the presented circle is homotopy equivalent to the circle.
main_result Path.CompPath.CircleNerveAmbient.circlePresented_topologicalRealization_homotopyEquiv
    uses [propext, Classical.choice, Quot.sound]

/-! ## Topological real projective spaces

Here RPⁿ is the actual quotient of nonzero Euclidean vectors by nonzero real scalar
multiplication, with its quotient topology. It is neither the one-point raw trace
carrier nor the group specified by a presentation. These results do not compute a
topological fundamental group or assert a covering-space property. -/

-- The projection from the unit sphere to RPⁿ is a quotient map.
main_result Path.Topology.TopologicalRealProjective.sphereProject_isQuotientMap
    uses [propext, Classical.choice, Quot.sound]

-- Two points of the unit sphere have the same image exactly when they are equal or antipodal.
main_result Path.Topology.TopologicalRealProjective.sphereProject_eq_iff_point
    uses [propext, Classical.choice, Quot.sound]

-- A continuous function on the unit sphere descends uniquely as a continuous
-- function on RPⁿ exactly when it is invariant under the antipodal map.
main_result Path.Topology.TopologicalRealProjective.sphereProject_descends_iff
    uses [propext, Classical.choice, Quot.sound]

-- The first two coordinate axes are distinct points of the projective plane.
main_result Path.Topology.TopologicalRealProjective.rp2_distinct_axes
    uses [propext, Classical.choice, Quot.sound]

end ComputationalPaths.MainResults
