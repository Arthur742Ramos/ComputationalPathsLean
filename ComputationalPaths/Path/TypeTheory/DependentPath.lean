/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Carry
import ComputationalPaths.Path.TypeTheory.DependentPath.ChainModel
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeLemmas
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeParts
import ComputationalPaths.Path.TypeTheory.DependentPath.Codes
import ComputationalPaths.Path.TypeTheory.DependentPath.CoefficientModel
import ComputationalPaths.Path.TypeTheory.DependentPath.CoefficientSound
import ComputationalPaths.Path.TypeTheory.DependentPath.Conservative
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsCoherent
import ComputationalPaths.Path.TypeTheory.DependentPath.DotLift
import ComputationalPaths.Path.TypeTheory.DependentPath.Dots
import ComputationalPaths.Path.TypeTheory.DependentPath.Examples
import ComputationalPaths.Path.TypeTheory.DependentPath.FamilyLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.FamilyPoints
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionModel
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.Gluing
import ComputationalPaths.Path.TypeTheory.DependentPath.GluingSound
import ComputationalPaths.Path.TypeTheory.DependentPath.InductionData
import ComputationalPaths.Path.TypeTheory.DependentPath.InductionValue
import ComputationalPaths.Path.TypeTheory.DependentPath.Inverses
import ComputationalPaths.Path.TypeTheory.DependentPath.LawTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.Laws
import ComputationalPaths.Path.TypeTheory.DependentPath.Leaves
import ComputationalPaths.Path.TypeTheory.DependentPath.Links
import ComputationalPaths.Path.TypeTheory.DependentPath.Model
import ComputationalPaths.Path.TypeTheory.DependentPath.NewLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoopsFunctions
import ComputationalPaths.Path.TypeTheory.DependentPath.PairValue
import ComputationalPaths.Path.TypeTheory.DependentPath.PathBicategory
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells
import ComputationalPaths.Path.TypeTheory.DependentPath.PathsBetweenPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.PointData
import ComputationalPaths.Path.TypeTheory.DependentPath.PresentedModel
import ComputationalPaths.Path.TypeTheory.DependentPath.Reach
import ComputationalPaths.Path.TypeTheory.DependentPath.SetGroupoid
import ComputationalPaths.Path.TypeTheory.DependentPath.SetRule
import ComputationalPaths.Path.TypeTheory.DependentPath.Soundness
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceBeta
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceLinks
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceValue
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax
import ComputationalPaths.Path.TypeTheory.DependentPath.TermModel
import ComputationalPaths.Path.TypeTheory.DependentPath.Transport
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle
import ComputationalPaths.Path.TypeTheory.DependentPath.TriangleAll
import ComputationalPaths.Path.TypeTheory.DependentPath.TriangleLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.Typing
import ComputationalPaths.Path.TypeTheory.DependentPath.UniqueTypes
import ComputationalPaths.Path.TypeTheory.DependentPath.Univalence
import ComputationalPaths.Path.TypeTheory.DependentPath.Universe
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseModel
import ComputationalPaths.Path.TypeTheory.DependentPath.Values
import ComputationalPaths.Path.TypeTheory.DependentPath.Witness
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessFunction
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessLift
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessMove
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessRules
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessSound
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessSteps
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTerm
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTriangle
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTypes
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessUniverse
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldReading
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldWitness
import ComputationalPaths.Path.TypeTheory.DependentPath.Worlds

/-!
# `DependentPath`

Index of the modules in `ComputationalPaths/Path/TypeTheory/DependentPath/`: families over the base,
dependent pairs, dependent functions, a universe and path induction over a presented groupoid.
-/
