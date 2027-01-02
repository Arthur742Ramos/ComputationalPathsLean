import Lake
open Lake DSL

package «computational_paths» where
  version := v!"0.5.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib ComputationalPaths where
  roots := #[`ComputationalPaths,
    `ComputationalPaths.Path.Algebra,
    `ComputationalPaths.Path.Category,
    `ComputationalPaths.Coherence,
    `ComputationalPaths.Comparison,
    `ComputationalPaths.Path.Confluence,
    `ComputationalPaths.Path.Context,
    `ComputationalPaths.Path.CoveringSpace,
    `ComputationalPaths.Logic,
    `ComputationalPaths.Examples,
    `ComputationalPaths.Path.HIT,
    `ComputationalPaths.Path.Homotopy,
    `ComputationalPaths.Path.OmegaGroupoidCompPaths,
    `ComputationalPaths.Path.OmegaGroupoid.AssocHigherBridge,
    `ComputationalPaths.Path.OmegaGroupoid.NativeWeakOmegaGroupoid,
    `ComputationalPaths.Path.OmegaGroupoid.PalomarStatement,
    `ComputationalPaths.Path.Rewriting]
  -- This library intentionally mixes legacy files with Mathlib's module-system
  -- imports. Declare that compatibility at the library boundary.
  allowNonModules := true

@[default_target]
lean_lib Challenge where
  roots := #[`Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

lean_lib CertifiedTorusPreimageTests where
  roots := #[`Tests.CertifiedTorusPreimageFixtures,
    `Tests.CertifiedTorusPreimageAdversarial,
    `Tests.CertifiedTorusPreimageBenchmarks]

lean_exe computational_paths where
  root := `Main
