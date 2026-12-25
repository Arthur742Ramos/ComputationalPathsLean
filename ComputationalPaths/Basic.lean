/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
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

An entry point that imports the basic `Path` definitions, the rewrite steps, `Rw`, `RwEq` and its
quotient, `SimpleEquiv`, and the groupoids of `Path.Groupoid`.  The only declaration made here is
the version string `libraryVersion`.
-/

namespace ComputationalPaths

/-- Library version marker.  Bump as the formalisation progresses. -/
def libraryVersion : String := "0.4.2"

end ComputationalPaths
