# Getting started

The library represents several kinds of paths. They share notation and ideas,
but their equality relations are different. Choose the interface that matches
the mathematical statement you want to prove.

## Install and build

Follow the [README](../README.md#build) to use the pinned Lean and Mathlib
versions, either through the existing Lake project or as a dependency in your
own project. If you want to reproduce a result, record the exact commit and
its manifest rather than using a moving branch.

From a checkout that contains this guide, build the complete worked example:

```bash
lake build ComputationalPaths.Examples.GettingStarted
```

The [example source](../ComputationalPaths/Examples/GettingStarted.lean) is
also imported by the default library target. It contains the five interfaces
below in one file; each section illustrates an actual declaration. You can
instead copy a small example into a file with the corresponding narrow import.

## Choose an import

| Question | Lean import |
|---|---|
| How do I construct or compose raw paths witnessing Lean equality? | `ComputationalPaths.Basic` |
| Why do raw paths with the same ends have equal rewrite classes? | `ComputationalPaths.Path.Rewrite.TraceCollapse` |
| Does the groupoid rewrite system on syntax terminate and have normal forms? | `ComputationalPaths.Path.Rewrite.GroupoidConfluence` |
| What is the fundamental group of the one-generator circle presentation? | `ComputationalPaths.Path.CompPath.CirclePresented` |
| Do distinct graph loops survive in the typed calculus? | `ComputationalPaths.Path.TypeTheory.TypedPath.Faithful` |
| How does transport act on the two-point family in the dependent calculus? | `ComputationalPaths.Path.TypeTheory.DependentPath.Examples` |
| How are derivations between base paths classified for a 2-complex? | `ComputationalPaths.Path.Homotopy.TwoComplex.Exact` |
| How are genuine continuous loops on finite tori classified? | `ComputationalPaths.Path.Topology.FiniteTorusWinding.Classification` |
| Which named results and axioms are checked in the build? | `ComputationalPaths.MainResults` |
| How do I import the entire library? | `ComputationalPaths` |

Narrow imports reduce the number of dependencies your project has to load.
They also make the scope of the intended API visible in a theorem file.

## Raw paths

```lean
import ComputationalPaths.Basic

namespace ComputationalPaths

noncomputable section

example (m n : Nat) : Path (m + n) (n + m) :=
  Path.ofEq (Nat.add_comm m n)

example (m n : Nat) : Path (m + n) (m + n) :=
  Path.trans (Path.ofEq (Nat.add_comm m n)) (Path.ofEq (Nat.add_comm n m))

end

end ComputationalPaths
```

A raw `Path` retains the list of steps as metadata and has a proof of equality.
Composition joins the step records, and the proof gives the semantic equality.
See [the core definitions](../ComputationalPaths/Path/Basic/Core.lean).

The raw rewrite relation is total on parallel paths: a path with no recorded
steps and a path with one recorded step may be distinct as records but become
rewrite equivalent. Do not use an arbitrary witness of `RwEq` to claim
that two different endpoints are equal or that a topological loop is trivial.

## Presented, typed and dependent paths

The one-generator circle presentation has an integer winding classifier. In
the example source, the winding number of the third power of the generating
loop is three. This is a result about the presented groupoid, not a
fundamental group computed from the raw equality trace quotient.

In the typed calculus, the zero-fold and one-fold loops are not identified by
`PathEq`; the source proves this using the injectivity of loop powers. The
dependent example goes further: transport around the generating loop swaps
two Boolean-valued sheets, and a single turn cannot also fix the starting
sheet. The dependent calculus has its own judgment and equality relation;
it does not replace Lean's own identity type.

## Genuine geometric paths

The [finite-torus example](../ComputationalPaths/Examples/GettingStarted.lean)
uses a different construction: Mathlib continuous paths, quotiented by
homotopy. Its classifier is a continuous group equivalence to the integer
lattice in the two-dimensional case. See the
[general finite-torus classifier](../ComputationalPaths/Path/Topology/FiniteTorusWinding/Classification.lean)
for the result in every finite dimension. This is not an equivalence from
the raw computational-path quotient.

The distinction is important enough that the library documents its
[limitations](../README.md#what-is-not-claimed) and
[corrections to earlier descriptions](../ERRATA.md).

## Find and audit results

- The [main result table](../README.md#main-results) links to theorem source
  files by subject.
- [MainResults.lean](../ComputationalPaths/MainResults.lean) records the
  qualified declarations and their exact transitive axiom lists.
- The [architecture guide](ARCHITECTURE.md) maps the import hubs and layers.
- The [axiom inventory](axioms.md) describes the proof boundary.

In an editor, use Go to Definition from a theorem name to see its exact type;
use `#check` to inspect the declaration and `#print axioms` to inspect its
axiom dependencies. A type-correct theorem may still have a weaker statement
than the intended mathematical result, so also read its definitions,
hypotheses and relevant examples. The repository's
[theorem audit guide](../.agents/skills/lean-theorem-audit/SKILL.md) records the
review procedure.
