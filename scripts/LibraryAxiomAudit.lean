import ComputationalPaths
import Lean.Util.CollectAxioms

/-!
Check the axiom dependencies of every compiled library declaration reachable from
the root import. Lean's own axiom collector follows dependencies transitively,
including dependencies in imported modules. Reject library axiom declarations
and every dependency other than the three standard Lean axioms.
-/

open Lean

private def forbiddenAxioms (used : Array Name) : Array Name :=
  used.filter fun ax => !(#[``propext, ``Classical.choice, ``Quot.sound].contains ax)

set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv

  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  for (name, info) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless (`ComputationalPaths).isPrefixOf env.header.moduleNames[index]! do continue
    count := count + 1
    if info.isAxiom then
      bad := bad.push m!"{name} is an axiom"
    for ax in forbiddenAxioms (← collectAxioms name) do
      bad := bad.push m!"{name} transitively uses {ax}"
  if count == 0 then
    throwError "no declarations found"
  unless bad.isEmpty do
    throwError "{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{count} declarations transitively use no axiom beyond propext, Classical.choice, Quot.sound"
