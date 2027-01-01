import Solution
import Lean.Util.CollectAxioms

open ComputationalPaths.Path.PalomarAssociativity

#print axioms assocStep_wellFounded
#print axioms assoc_normalizes
#print axioms rightComb_irreducible
#print axioms assoc_reduces_confluent
#print axioms assoc_rwEq_iff_freeSemigroup_eq
#print axioms assoc_rwEq_iff_assocQuotient_eq
#print axioms pentagon_route_counts
#print axioms pentagon_routes_distinct

-- The per-result inventories in formalization.yaml are checked against the
-- actual pinned environment, rather than merely accepted from metadata.
run_cmd do
  let expected : Array (Lean.Name × Array Lean.Name) := #[
    (``assocStep_wellFounded, #[`propext, `Classical.choice]),
    (``assoc_normalizes, #[`propext, `Quot.sound]),
    (``rightComb_irreducible, #[`propext]),
    (``assoc_reduces_confluent, #[`propext, `Quot.sound]),
    (``assoc_rwEq_iff_freeSemigroup_eq, #[`propext, `Quot.sound]),
    (``assoc_rwEq_iff_assocQuotient_eq, #[`propext, `Quot.sound]),
    (``pentagon_route_counts, #[]),
    (``pentagon_routes_distinct, #[])]
  for (name, permitted) in expected do
    let actual ← Lean.collectAxioms name
    unless actual.size == permitted.size && actual.all permitted.contains do
      throwError "Unexpected exact Palomar axiom inventory for {name}: {actual}; expected {permitted}"
  Lean.logInfo "All eight exact Palomar axiom inventories match."
