/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Along
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.AlongTriv
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Apart
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Areas
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.AreasMap
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Base
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.BothRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ClosedPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Codes
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.CoreTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.EvalStage
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.EvalSubst
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.EvalUnique
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Evaluation
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Exact
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ExpansionLoop
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ExtEta
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Fm
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Forms
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Glue
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.GlueComp
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Interpretation
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Inverse
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Lines
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Operations
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Pairs
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.PathOperations
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Realign
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Sizes
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundExtEta
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundPairs
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundValueRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundValues
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Soundness
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Squares
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Stages
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Stokes
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.TermAreas
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.UnivComp
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Univalence
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ValueRulesCell
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Values

/-!
# A model with functions and a univalent universe

This folder has a model of the dependent calculus with functions and a univalent universe, and what
follows from it.

1. **Types.**  A stage is a cube of corners (`Stages`), and a type over a stage is a family with
   composites of open boxes (`Fm`).  There are pairs, functions, paths and a universe
   (`Pairs`, `Functions`, `UnivComp`), and a map with an inverse gives a path in the universe
   (`Univalence`).
2. **Terms.**  The value of a term is a relation (`Evaluation`).  A term has at most one value
   (`EvalUnique`), and all rules of the calculus hold (`Soundness`: `Corner.sound`).  Natural
   numbers are the same at every stage, and recursion is recursion on the number.
3. **Areas.**  The base has a given first and second homotopy group (`Base`).  A loop has a
   holonomy, and a path between loops has an area (`Areas`, `TermAreas`).
4. **Results.**  With functions and a universe together, the cells generate all closed paths between
   base paths exactly if the calculus has its three rules (`Exact`:
   `cells_generate_iff_generating`).  Two value rules for extensionality need a law that relates
   them (`BothRules`, `SoundValueRules`), and an expansion path next to the value rule needs a
   triangle rule (`ExpansionLoop`).
   Different derivations stay apart exactly if no two cells have the same sides (`Apart`:
   `derivations_apart_iff_universe`).

The names in the files are short, because they are used often: `St` is a stage, `Fm` a type over a
stage, `Sec` a section, `T` a type that remembers its form, `Dv` a value, `Ev` the interpretation,
`Bs` a point of the base.
-/
