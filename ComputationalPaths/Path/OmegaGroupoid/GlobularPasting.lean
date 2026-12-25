/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Chain
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Diagram
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Cut
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Flattening
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.StrictModel
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Collection

/-!
# Recursively labelled globular pasting diagrams

Objects label dimension zero. In dimension `n+1`, a diagram is a composable
chain of `n`-diagrams in hom globular sets. The carrier and adjacent boundary
maps are defined by genuine dimension recursion. Natural globular flattening
satisfies both unit equations and associativity, giving a lawful monad. The
free strict-category universal property is not yet claimed.

## Parts

- `Chain`: chains of labelled edges
- `Diagram`: pasting diagrams
- `Cut`: composition along a cut
- `Flattening`: flattening and the pasting monad
- `StrictModel`: strict models and the free construction
- `Collection`: collections and operads
-/
