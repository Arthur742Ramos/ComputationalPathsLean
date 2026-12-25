/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Aspherical
import ComputationalPaths.Path.Homotopy.TwoComplex.BaseArrow
import ComputationalPaths.Path.Homotopy.TwoComplex.Coherence
import ComputationalPaths.Path.Homotopy.TwoComplex.Counts
import ComputationalPaths.Path.Homotopy.TwoComplex.Derivation
import ComputationalPaths.Path.Homotopy.TwoComplex.Disc
import ComputationalPaths.Path.Homotopy.TwoComplex.Exact
import ComputationalPaths.Path.Homotopy.TwoComplex.Named
import ComputationalPaths.Path.Homotopy.TwoComplex.OverPoint
import ComputationalPaths.Path.Homotopy.TwoComplex.PushPoint
import ComputationalPaths.Path.Homotopy.TwoComplex.Surfaces
import ComputationalPaths.Path.Homotopy.TwoComplex.Words

/-!
# Paths between paths in a 2-complex

A 2-complex presents a groupoid by edges and cells.  This folder studies the derivations that
identify two base paths, up to the laws of a 2-groupoid.

* `Derivation`: 2-complexes, derivations and their equality.
* `Coherence`: derivations in a bicategory whose arrows have inverses.  Equal derivations have the
  same 2-cell, and so do all uses of the groupoid laws between two base paths.
* `OverPoint`: the vertices of the complex with an arrow from a given object, in such a bicategory.
  They form a groupoid, whose arrows detect whether a 2-cell comes from a derivation.
* `Words`: base paths with given ends are words in a free group.
* `Counts`: how often a derivation uses each cell at each place, and the boundary of a count.
* `Disc`: the group of discs at a vertex, the free crossed module of the presentation.
* `Exact`: the main theorem.  Derivations are determined by their counts, and the counts that
  occur are the solutions of one linear equation.
* `Aspherical`: complexes in which any two derivations of an equality are equal, and a criterion.
* `Surfaces`: the presentation of a compact surface is aspherical, except for the sphere and the
  projective plane, whose second homotopy group is `ℤ`.
-/
