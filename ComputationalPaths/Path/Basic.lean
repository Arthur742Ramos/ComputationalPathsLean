/-
# Basic combinators for computational paths

Umbrella module that re-exports the core definitions, congruence machinery, and
UIP consequences for computational paths.
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Basic.Context
import ComputationalPaths.Path.Basic.Congruence
import ComputationalPaths.Path.Basic.Globular
import ComputationalPaths.Path.Basic.UIP
import ComputationalPaths.Path.Basic.PathAlgebra
import ComputationalPaths.Path.Basic.PathInduction
import ComputationalPaths.Path.Basic.HigherPaths
import ComputationalPaths.Path.Basic.PathEquivalence

/-!
# Umbrella import for the basics of computational paths

This module only imports the files under `ComputationalPaths/Path/Basic/`: core
definitions, contexts, congruence, globular and higher paths, UIP consequences,
path algebra, path induction and path equivalence.  It declares nothing itself.
-/

namespace ComputationalPaths
namespace Path

universe u

end Path
end ComputationalPaths
