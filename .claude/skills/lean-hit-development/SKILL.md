---
name: lean-hit-development
description: Add a space or presentation to ComputationalPaths/Path/CompPath, such as a surface, wedge or lens space, with a loop-expression quotient and an encode/decode equivalence.
---

# Adding a space construction

Follow an existing pair: `CircleCompPath.lean` holds the expressions, relation,
quotient and encode/decode, and `CircleStep.lean` packages the equivalence.
`TorusStep.lean`, `KleinBottle.lean` and `BouquetN.lean` are larger examples.

## Say which loops you computed

Two different objects have been called `π₁` here:

- **Synthetic**: a quotient of loop *expressions* you define, by a relation you
  define. `circlePiOneEquivInt` (`≃ ℤ`) and `torusPiOneEquivIntProd` (`≃ ℤ × ℤ`)
  are of this kind.
- **Genuine**: `PathRwQuot`, the paths of the carrier type modulo `RwEq`. For
  every carrier `PathRwQuot A a b ≃ PLift (a = b)`, so its loop fibers are
  contractible.

`QuotientPathInduction.no_loop_quotient_equiv_of_not_contractible` rules out an
equivalence between the genuine loops and a nontrivial group. A new
construction here is synthetic: say so in the module docstring, and don't
describe it as the fundamental group of the Lean type. `ERRATA.md` records the
earlier claims this corrected. For topological fundamental groups, see
`ComputationalPaths/Path/Topology/`.

## Steps

1. Define the point type, the basepoint and the loop expressions, with
   constructors for the generators, `refl`, `symm` and `trans`.
2. Define the relation. If it is "same encoded value", as for the circle, the
   quotient matches the target by construction, so say that in the docstring. A
   relation given by generators and relators makes the equivalence a real theorem.
3. Define `encode` and `decode` on the quotient, prove both round trips, and
   package them as a `SimpleEquiv` (`Path/Rewrite/SimpleEquiv.lean`).
4. Import the module from `ComputationalPaths/Path.lean` so that it is built.
5. Run the checks in the `lean-build` skill.
