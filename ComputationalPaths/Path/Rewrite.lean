/-
# Rewriting system on computational paths

This module captures the fragment of the `rw`-rewrite system from the paper
concerned with symmetry and transitivity.  We provide the basic rewrite steps
and the reflexive/transitive closure `Rw`, together with its symmetric
reflexive/transitive closure `RwEq`.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.Step
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.LNDEQ
import ComputationalPaths.Path.Rewrite.Termination
import ComputationalPaths.Path.Rewrite.Confluence
import ComputationalPaths.Path.Rewrite.ConfluenceProof
import ComputationalPaths.Path.Rewrite.Normalization
import ComputationalPaths.Path.Rewrite.NormalizationDerived
import ComputationalPaths.Path.Rewrite.PathNormalizationDecision
import ComputationalPaths.Path.Rewrite.PathExpr
import ComputationalPaths.Path.Rewrite.ExprConfluence
import ComputationalPaths.Path.Rewrite.PathExprConfluence
import ComputationalPaths.Path.Rewrite.StringRewriting
import ComputationalPaths.Path.Rewrite.TermRewriting
import ComputationalPaths.Path.Rewrite.Benchmark
import ComputationalPaths.Path.Rewrite.CompletionTheorem
import ComputationalPaths.Path.Rewrite.ConfluenceDeep
import ComputationalPaths.Path.Rewrite.ConfluenceDeepType
import ComputationalPaths.Path.Rewrite.ConfluenceFull
import ComputationalPaths.Path.Rewrite.ConfluenceVariations
import ComputationalPaths.Path.Rewrite.CriticalPairEnum
import ComputationalPaths.Path.Rewrite.DiamondProperties
import ComputationalPaths.Path.Rewrite.KnuthBendix
import ComputationalPaths.Path.Rewrite.MinimalAxioms
import ComputationalPaths.Path.Rewrite.NormByEval
import ComputationalPaths.Path.Rewrite.PathTactic
import ComputationalPaths.Path.Rewrite.PathTacticExamples
import ComputationalPaths.Path.Rewrite.PostComposition
import ComputationalPaths.Path.Rewrite.RewritingConfluenceDeep
import ComputationalPaths.Path.Rewrite.RewritingDeep
import ComputationalPaths.Path.Rewrite.ScopedCompletion
import ComputationalPaths.Path.Rewrite.Squier
import ComputationalPaths.Path.Rewrite.SquierDeep
import ComputationalPaths.Path.Rewrite.StepClassification
import ComputationalPaths.Path.Rewrite.StripLemma
import ComputationalPaths.Path.Rewrite.TerminationTight
import ComputationalPaths.Path.Rewrite.TypedExpr
import ComputationalPaths.Path.Rewrite.WordProblem

/-!
  This file serves as an umbrella import for the modular rewrite system.
-/
