import ComputationalPaths

/-!
Check the axioms of the whole compiled library: no declaration of a `ComputationalPaths`
module is an axiom, and none refers directly to an axiom other than Lean's own three.
What Lean's and Mathlib's own proofs use is not traced here.  `ComputationalPaths/MainResults.lean`
traces the main theorems all the way down.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  for (name, info) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless (`ComputationalPaths).isPrefixOf env.header.moduleNames[index]! do continue
    count := count + 1
    if info.isAxiom then
      bad := bad.push m!"{name} is an axiom"
    for used in info.getUsedConstantsAsSet.toList do
      if let some (.axiomInfo _) := env.find? used then
        unless allowed.contains used do
          bad := bad.push m!"{name} uses {used}"
  unless bad.isEmpty do
    throwError "{MessageData.joinSep bad.toList "\n"}"
  if count == 0 then
    throwError "no declarations found"
  logInfo m!"{count} declarations use no axiom beyond propext, Classical.choice, Quot.sound"
