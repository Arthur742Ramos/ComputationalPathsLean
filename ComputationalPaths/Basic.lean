/-
# Core exports for the Computational Paths library

Import this file to access the foundational definitions for computational
paths.  Additional modules provide rewrite systems and higher-structure
constructions.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.Step
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Groupoid

/-!
# Core imports

An entry point that imports the basic `Path` definitions, the rewrite steps, `Rw`, `RwEq`
and its quotient, `SimpleEquiv`, and the groupoid packaging of `Path.Groupoid`.
The only declaration made here is the version string `libraryVersion`.
-/

namespace ComputationalPaths

/-- Library version marker.  Bump as the formalisation progresses. -/
def libraryVersion : String := "0.1.0"

end ComputationalPaths
