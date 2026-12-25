/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.FiniteTorusWinding.Classification
import ComputationalPaths.Path.Topology.FiniteTorusWinding.CoordinateMap
import ComputationalPaths.Path.Topology.FiniteTorusWinding.MatrixAction
import ComputationalPaths.Path.Topology.FiniteTorusWinding.MatrixCokernel
import ComputationalPaths.Path.Topology.FiniteTorusWinding.MatrixMap
import ComputationalPaths.Path.Topology.FiniteTorusWinding.LoopCokernel

/-!
# Finite-dimensional topological torus winding

For every `n`, genuine based loops in the finite product `(S¹)ⁿ`, modulo
endpoint-fixed homotopy, are classified by `Fin n → ℤ`.  The classification
is first proved algebraically by coordinate winding and explicit standard
loops, then upgraded to a homeomorphism for the compact-open/final quotient
topology.  In particular, the quotient is discrete, its quotient square is a
quotient map, and loop-class composition and reversal are continuous for the
ordinary product topology.  The classifier is also a continuous
multiplicative equivalence to the integer lattice (viewed through
`Multiplicative`), so quotient concatenation is commutative at the zero
basepoint and, by continuous basepoint transport, at every torus point.
The abelian target transport theorem further shows that the resulting
path-based lattice classifier at each point is independent of the explicit
path used to transport it.  Coordinate-selection maps between finite tori
act on winding vectors by the corresponding reindexing map, both before and
after passage to the quotient, and the maps themselves satisfy explicit
identity and composition laws.  The continuous multiplicative lattice
classifier satisfies the same reindexing equation, including maps between
different dimensions.  The standard-loop representatives and the quotient
decoder satisfy the same reindexing equations.  The lattice reindexings are
also packaged as continuous additive morphisms with the corresponding
identity and composition laws.  When the index map is an equivalence,
the torus coordinate map and lattice reindexing are upgraded to continuous
homeomorphisms and additive equivalences, with matching coherence laws.
Surjective and injective index maps additionally give the exact injectivity
and surjectivity behavior of the torus map, lattice reindexing, and typed
quotient map, including converses.  The typed quotient maps compose
contravariantly and are additive homomorphisms for the transported winding
groups (continuously for the discrete quotient topologies); their kernels are
exactly the classes whose winding vanishes on the image of the index map.  At
arbitrary torus basepoints, the same coordinate maps are exposed as continuous
multiplicative homomorphisms with explicit identity/composition laws, and the
canonical basepoint classifiers factor their action through the lattice
reindexing.  The same classifiers transport the exact fiber-constant image,
injectivity/surjectivity converses, and kernel characterization to every
torus basepoint.  Finally, arbitrary integer matrices (not only coordinate
selections) define continuous torus maps whose winding actions, standard
representatives, typed quotient maps, images, kernels, injectivity and
surjectivity, and additive quotient homomorphisms all satisfy matching
matrix-composition and identity laws.
At arbitrary basepoints, the induced continuous multiplicative homomorphisms
commute with explicit basepoint transport, and both the path-based and
canonical winding classifiers satisfy the corresponding matrix naturality
square, with the endpoint cast made explicit.
The canonical classifier also transports exact matrix image, kernel,
injectivity, and surjectivity criteria to arbitrary basepoints.
The arbitrary-basepoint matrix homomorphisms satisfy typed composition and
identity laws as well, with the endpoint equalities induced by matrix-map
coherence transported explicitly.
An explicit two-sided integer-matrix inverse is upgraded at every level to an
additive lattice equivalence, a torus homeomorphism, and a quotient
homeomorphism and continuous additive equivalence for the transported loop
groups at the canonical basepoint.  At every arbitrary torus basepoint, the
corresponding quotient homomorphism is likewise upgraded to a continuous
multiplicative equivalence, with explicit injectivity and surjectivity
corollaries.
For square matrices, the lattice and canonical quotient actions satisfy the
sharp determinant criteria: injectivity is equivalent to a nonzero determinant,
while surjectivity is equivalent to a unit determinant.  A unimodular matrix's
canonical nonsingular inverse then supplies the preceding equivalences without
requiring an inverse as an extra hypothesis, including at arbitrary
basepoints.
For every nonzero determinant, the winding-lattice cokernel is finite with
cardinality `Int.natAbs (Matrix.det A)`.  The canonical quotient image has the
same finite index, and its quotient cardinality and finiteness are exposed
explicitly as well.
For composable non-singular square matrices, the determinant index is
multiplicative, and composition is refined to a short exact sequence of
cokernels: the induced composition embedding is injective and the canonical
projection onto the second cokernel is surjective with that image as kernel,
on both the winding and topological quotient sides.
The lattice cokernel is additionally presented, via Smith normal form, as a
coordinatewise product of `ZMod` factors for arbitrary rank: zero factors
retain the free part, while nonzero factors are the finite cyclic torsion
factors.  The full-rank image theorem and exact product cardinality are made
available as finite specializations.  The same arbitrary-rank presentation is
transported through the winding equivalence to the canonical quotient
cokernel of the induced torus homomorphism, now as an explicit additive
equivalence.  Finally, the quotient of the
composition cokernel by the projection kernel is identified with the second
cokernel by an explicit first-isomorphism additive equivalence, whose action
on quotient representatives is proved directly.
The underlying cokernel construction is also factored through a general
first-isomorphism package for arbitrary composable additive homomorphisms.
The induced map and projection have direct quotient-representative formulas,
so the package can be used without unfolding the underlying quotient maps.
Consequently, rectangular integer matrices in any composable dimensions
inherit the same short-exact sequence whenever the second matrix action is
injective, and the corresponding finite-torus quotient maps satisfy the same
statement.
For every composable additive cokernel sequence, the composite cokernel
exponent divides the product of the two successive cokernel exponents.  This
bound is proved without an injectivity assumption and is exposed for
rectangular lattice and finite-torus matrix maps, including canonical
`matrixCompose` notation.
When the second map is injective, the same exact sequence multiplies
`Nat.card`: the composite cokernel cardinality is the product of the two
successive cokernel cardinalities, again in both rectangular presentations.
On the finite-torus side this product identity is also available directly
from injectivity of the underlying lattice action, with the quotient
injectivity equivalence discharged explicitly.
The same hypothesis gives a finiteness equivalence: the composite cokernel is
finite exactly when both successive cokernels are finite, with direct and
`matrixCompose` forms on the lattice and finite-torus sides.
Under injectivity of the second map, each successive exponent divides the
composite exponent, so their least common multiple is a sharp lower bound.
Together with the product upper bound this records the exact lcm-to-product
interval for every such short exact sequence.
When the two successive cokernel exponents are coprime, injectivity of the
second map sharpens the divisibility bound to an exact product equality.  This
coprime exponent theorem is exposed abstractly and through the rectangular
lattice and finite-torus matrix interfaces, including explicit composition and
canonical `matrixCompose` forms; on the finite-torus side it is also available
from injectivity of the underlying lattice action.
For square matrices, coprimality of the determinant absolute values supplies
the exponent coprimality through the adjugate bounds.  Hence a nonzero
determinant for the second matrix plus coprime determinant absolute values
forces the same exact exponent product on both lattice and finite-torus
cokernels, including canonical `matrixCompose` forms.
At every prime `p`, the exact sequence also has a prime-support law: `p`
divides the composite exponent exactly when it divides at least one
successive exponent.  The result is transported to rectangular lattice and
finite-torus matrices, including canonical `matrixCompose` forms, and feeds
directly into the prime-power Smith decomposition.
For square matrices, a nonzero determinant of the second factor supplies the
injectivity hypothesis automatically, so the same prime-support law is
available directly from determinant assumptions on both cokernel sides.
The Smith presentation sharpens this to a factor-level criterion: for every
prime `p`, `p` divides a cokernel exponent exactly when it divides at least
one Smith-factor modulus, on both lattice and finite-torus sides.
The induced cokernel map also has the exact converse criterion that its
composite-image preimage equals the first image.
The rectangular composite ranges are additionally identified with the ranges
of `matrixAction (matrixCompose A B)` and
`matrixMapQuotientAddHom (matrixCompose A B)`.  The short-exact statements
and converse criteria are exposed in these canonical matrix-composition forms
as well, so clients need not unfold the homomorphism composition.
Finally, the winding equivalence lifts from image subgroups to an explicit
additive equivalence between every rectangular finite-torus cokernel and its
integer-lattice cokernel.  In the composite form, this equivalence is proved
natural for both the cokernel embedding and projection, so the topological and
lattice exact sequences are related by a checked commutative diagram.  The
named square-matrix `matrixCompose` maps expose the same naturality laws
directly at their canonical target types.  A single rectangular certificate
packages both short-exact sequences and both commuting squares under the
shared injectivity hypothesis.  The equivalence also transports cardinality
and finiteness for individual matrices and explicit composites, without a
square-dimension or finiteness assumption.
The Smith-normal-form product is generalized to rectangular maps with full
target rank and transported to their finite-torus cokernels as well.  The
lattice finite-cokernel condition is characterized exactly by full target
rank, and the arbitrary-rank factorization identifies this condition with the
absence of zero Smith factors on both the lattice and finite-torus sides.
In the square nonsingular specialization, the Smith-modulus product is proved
to equal the determinant index `Int.natAbs (Matrix.det A)` on both sides.
The product formula itself is also established for arbitrary rank, with
`Nat.card = 0` on precisely the infinite cases.
The same arbitrary-rank presentation identifies the additive exponent with
the lcm of the Smith-factor moduli, so a zero factor forces exponent zero and
records the free summand both elementwise and globally.
Equivalently, exponent zero is characterized by the presence of a zero Smith
factor, and for rectangular lattice and finite-torus matrix cokernels this is
exactly failure of full target rank.
More generally, a proposed global annihilator `k` is divisible by the Smith
exponent exactly when every Smith-factor modulus divides `k`, with a zero
factor forcing `k = 0`.
The sharp trivial-cokernel boundary is the exponent-one case: the exponent is
one exactly when every Smith factor has unit absolute value.
Consequently, a rectangular lattice or finite-torus matrix action is
surjective exactly when all of its Smith factors have unit absolute value.
For square matrices, the adjugate annihilator also gives the global bound
`AddMonoid.exponent (cokernel) ∣ Int.natAbs (Matrix.det A)`, including the
singular case.
The finite/infinite dichotomy is equivalently global: each Smith cokernel is
finite exactly when its exponent is nonzero, so the zero-exponent criterion is
also a complete finiteness test.
The same coordinates give exact divisibility membership tests for the matrix
images, including the vanishing equations forced by zero factors.
The topological Smith equivalence has a proved quotient-representative formula
so this coordinate decoder is directly usable on loop classes.
Whenever the Smith factors are all nonzero, the cyclic factors are refined by
the Chinese remainder theorem into an explicit product of prime-power cyclic
groups, on both the lattice and finite-torus cokernels, with a representative
formula for the refined decoder.
The refined product has an exact cardinality formula as well: its prime-power
orders multiply back to each Smith modulus, and the lattice and finite-torus
cokernel cardinalities are thereby identified with the full double product.
Its additive exponent is also identified exactly with the least common multiple
of the Smith moduli, so the prime-power presentation records the precise
annihilator of the finite cokernel rather than only its order.
The same Smith coordinates give an elementwise annihilation criterion: a
multiple of a lattice or finite-torus cokernel class vanishes exactly when
each transformed coordinate is divisible by the corresponding multiple of
its Smith factor, including the zero-factor equations.
The additive order of each class is the lcm of the additive orders of its
decoded Smith coordinates, with a nonzero `ZMod 0` coordinate recording an
infinite-order free component.
When all factors are nonzero, each finite coordinate order is computed
explicitly as its Smith modulus divided by the gcd with the transformed
integer coordinate.
An arbitrary-rank class has infinite order exactly when a zero Smith factor
carries a nonzero transformed coordinate, so the free part is detected
elementwise.
Equivalently, a natural number is a multiple of a class's additive order
exactly when it satisfies the corresponding coordinatewise Smith divisibility
equations, including the free-coordinate vanishing constraints.
Conversely, a class has finite additive order exactly when every zero Smith
factor carries a zero transformed coordinate; this torsion test is exposed on
the lattice and finite-torus matrix representatives as well.
For every square matrix, the adjugate gives an explicit preimage of each
determinant multiple, so the determinant annihilates both the lattice and
finite-torus cokernel classes.  This annihilator certificate is proved before
the non-singular cardinality theorem and does not require a determinant
nonvanishing hypothesis.

## Parts

- `Classification`: loops in the finite torus and their winding vectors
- `CoordinateMap`: coordinate maps between tori
- `MatrixAction`: integer matrices on the lattice
- `MatrixCokernel`: cokernels of integer matrices
- `MatrixMap`: torus maps of integer matrices
- `LoopCokernel`: cokernels on classes of loops
-/
