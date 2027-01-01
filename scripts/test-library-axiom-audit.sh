#!/usr/bin/env bash
# Run with the project's pinned Lean on PATH (lake env bash ...).
set -euo pipefail

audit="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/LibraryAxiomAudit.lean"
fixture="$(mktemp -d)"
trap 'rm -rf -- "$fixture"' EXIT
cd "$fixture"

# Use only the disposable module and Lean's own sysroot, not the real library.
export LEAN_PATH="$fixture"

cat > ComputationalPaths.lean <<'LEAN'
import Lean
def cleanProbe : Nat := 7
theorem cleanProof : True := True.intro
theorem classicalProbe (a b : Prop) (h : a ↔ b) : a = b := propext h
LEAN
lean -o ComputationalPaths.olean ComputationalPaths.lean
lean "$audit" > positive.log
grep -F '3 declarations transitively use no axiom beyond' positive.log

# The axiom and intermediary live in another module, so scanning only library
# declarations and their direct references cannot detect the dependency.
cat > Foreign.lean <<'LEAN'
import Lean
axiom importedForbidden : True
theorem importedIntermediate : True := importedForbidden
LEAN
cat > ComputationalPaths.lean <<'LEAN'
import Foreign
theorem libraryRelay : True := importedIntermediate
LEAN
lean -o Foreign.olean Foreign.lean
lean -o ComputationalPaths.olean ComputationalPaths.lean
if lean "$audit" > indirect.log 2>&1; then
  echo "Expected the indirect forbidden axiom to be rejected" >&2
  exit 1
fi
grep -F 'libraryRelay transitively uses importedForbidden' indirect.log

# Direct library axioms must also remain forbidden.
cat > ComputationalPaths.lean <<'LEAN'
import Lean
axiom declaredForbidden : True
LEAN
lean -o ComputationalPaths.olean ComputationalPaths.lean
if lean "$audit" > direct.log 2>&1; then
  echo "Expected a direct library axiom to be rejected" >&2
  exit 1
fi
grep -F 'declaredForbidden is an axiom' direct.log

echo 'Axiom audit regression controls passed'
