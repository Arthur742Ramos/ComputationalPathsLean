import ComputationalPaths.Path.TypeTheory.DependentPath
import ComputationalPaths.Path.TypeTheory.QuotientPathInduction
import ComputationalPaths.Path.CompPath.CirclePresented
import ComputationalPaths.Path.CompPath.TorusPresented
import ComputationalPaths.Path.CompPath.PresentedSeifertVanKampen
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Refer to the actual private imported helper (not a copied implementation).
elab "firstWitnessDiagnostic" : term => do
  let n := Name.str (Name.str (Name.str
    (Name.num `_private.ComputationalPaths.Path.TypeTheory.DependentPath.FindNumeral 0)
    "ComputationalPaths") "DependentPath") "firstWitness"
  return mkConst n

-- Executable regression controls: a later existence witness must not skip an
-- earlier successful index; handle immediate and longer unique successes.
#eval do
  let results := [
    (firstWitnessDiagnostic (fun n => n = 2 ∨ n = 5) ⟨5, Or.inr rfl⟩).val,
    (firstWitnessDiagnostic (fun n => n = 0 ∨ n = 7) ⟨7, Or.inr rfl⟩).val,
    (firstWitnessDiagnostic (fun n => n = 1000) ⟨1000, rfl⟩).val]
  unless results == [2, 0, 1000] do
    throw (IO.userError s!"first-witness regression: {results}")
  IO.println s!"EXECUTABLE FIRST-WITNESS CONTROLS: {results}"

example : (firstWitnessDiagnostic (fun n => n = 2 ∨ n = 5) ⟨5, Or.inr rfl⟩).val = 2 := by
  let k := firstWitnessDiagnostic (fun n => n = 2 ∨ n = 5) ⟨5, Or.inr rfl⟩
  rcases k.property.1 with h | h
  · exact h
  · have hlt : 2 < k.val := by rw [h]; decide
    exact False.elim (k.property.2 2 hlt (Or.inl rfl))

example : (firstWitnessDiagnostic (fun n => n = 2 ∨ n = 5) ⟨5, Or.inr rfl⟩).val ≠ 5 := by
  intro h
  let k := firstWitnessDiagnostic (fun n => n = 2 ∨ n = 5) ⟨5, Or.inr rfl⟩
  change k.val = 5 at h
  have hlt : 2 < k.val := by rw [h]; decide
  exact k.property.2 2 hlt (Or.inl rfl)


-- Match Lean's axiom collector's type/body/constructor dependencies for source diagnostics.
private def deps (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let ds := ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    match ci with
    | .inductInfo v => ds ++ v.ctors.toArray
    | _ => ds

private def inProject (n : Name) : Bool :=
  n.toString.startsWith "ComputationalPaths." || n.toString.startsWith "_private.ComputationalPaths."

set_option maxHeartbeats 10000000 in
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  for stem in ["searchAccessible", "firstFrom", "firstWitness"] do
    let n := Name.str (Name.str (Name.str
      (Name.num `_private.ComputationalPaths.Path.TypeTheory.DependentPath.FindNumeral 0)
      "ComputationalPaths") "DependentPath") stem
    unless (env.find? n).isSome do
      throwError "Missing actual imported helper: {n}"
    let axs ← Lean.collectAxioms n
    logInfo m!"ACTUAL SEARCH HELPER {stem}: {axs.toList}"
    unless axs.all (fun ax => ax == `propext || ax == `Quot.sound) do
      logError m!"Unexpected axiom in actual search helper {stem}: {axs.toList}"

  let roots := #[
    ``ComputationalPaths.Path.QuotientPathInduction.groupoid_fragment_not_total,
    ``ComputationalPaths.Path.CompPath.CirclePresented.OneGenerator.piOneGroupEquivInt,
    ``ComputationalPaths.Path.CompPath.TorusPresented.piOneGroupEquivIntProd,
    ``ComputationalPaths.Path.CompPath.PresentedSeifertVanKampen.figureEightPresented_noncommutative,
    ``ComputationalPaths.DependentPath.exists_connected_quote,
    ``ComputationalPaths.DependentPath.exists_connected_transport,
    ``ComputationalPaths.DependentPath.connected_pi_iff,
    ``ComputationalPaths.DependentPath.Families.Coherent.hasNumerals,
    ``ComputationalPaths.DependentPath.Families.Coherent.findNumeral,
    ``ComputationalPaths.DependentPath.Exp.infer_iff_tm,
    ``ComputationalPaths.DependentPath.hasNumerals_of_not_universe,
    ``ComputationalPaths.DependentPath.transport_codePath,
    ``ComputationalPaths.DependentPath.univ_connected_iff,
    ``ComputationalPaths.DependentPath.exists_connected_ua,
    ``ComputationalPaths.DependentPath.ua_connected_iff,
    ``ComputationalPaths.DependentPath.sphere_loops_trivial,
    ``ComputationalPaths.DependentPath.Connected.triangle,
    ``ComputationalPaths.DependentPath.disc_loops_trivial,
    ``ComputationalPaths.DependentPath.codeTriangle_iff_pack,
    ``ComputationalPaths.DependentPath.Connected.packCorrected_triangle,
    ``ComputationalPaths.DependentPath.Plot.expansionLoop_ok,
    ``ComputationalPaths.DependentPath.Derivable.splitTriangle,
    ``ComputationalPaths.DependentPath.Derivable.unproj,
    ``ComputationalPaths.DependentPath.SplitOnly.connected_iff,
    ``ComputationalPaths.DependentPath.Printed.Derivable.tr,
    ``ComputationalPaths.DependentPath.addsNothing_iff,
    ``ComputationalPaths.DependentPath.addsNothing₂_iff,
    ``ComputationalPaths.DependentPath.Contractible.pi_addsNothing,
    ``ComputationalPaths.DependentPath.Connected.etaCorrected_triangle,
    ``ComputationalPaths.DependentPath.triangle_iff_pairEta,
    ``ComputationalPaths.DependentPath.extCorrected_hasValues_iff,
    ``ComputationalPaths.DependentPath.extBeta_iff,
    ``ComputationalPaths.DependentPath.extBeta_iff_refl,
    ``ComputationalPaths.DependentPath.World.HasValues.extCorrected,
    ``ComputationalPaths.DependentPath.Connected.univ_two_path
  ]
  for control in #[``Int.emod_two_eq, ``Nat.mod_two_eq_zero_or_one,
      ``Nat.add_mod, ``Int.emod_nonneg, ``Int.emod_lt_of_pos,
      ``Int.eq_ofNat_of_zero_le, ``Int.ofNat_lt] do
    logInfo m!"CONTROL {control}: {(← Lean.collectAxioms control).toList}"
  let mut choiceCache : NameMap Bool := {}
  let mut externalRoots : NameSet := {}
  let mut emittedEdges : NameMap NameSet := {}
  let mut mismatches : Array (Name × Array Name) := #[]
  for root in roots do
    let axs ← Lean.collectAxioms root
    logInfo m!"ROOT {root} {axs.toList}"
    let expected := if root == ``ComputationalPaths.Path.QuotientPathInduction.groupoid_fragment_not_total
      then #[`propext] else #[`propext, `Quot.sound]
    unless axs.size == expected.size && axs.all expected.contains do
      mismatches := mismatches.push (root, axs)
    unless axs.contains `Classical.choice do
      continue
    let mut pending : Array (Name × List Name) := #[(root, [root])]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < pending.size do
      let (n, path) := pending[i]!
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      if !inProject n then
        externalRoots := externalRoots.insert n
        logInfo m!"FRONTIER {root}: {path.reverse}"
        continue
      let mut any := false
      for d in deps env n do
        let usesChoice ← match choiceCache.find? d with
          | some b => pure b
          | none => do
            let b := (← Lean.collectAxioms d).contains `Classical.choice
            choiceCache := choiceCache.insert d b
            pure b
        if usesChoice then
          any := true
          unless inProject d do
            let old := (emittedEdges.find? n).getD {}
            unless old.contains d do
              emittedEdges := emittedEdges.insert n (old.insert d)
              logInfo m!"EXTERNAL EDGE {n} -> {d}"
          unless seen.contains d do
            pending := pending.push (d, d :: path)
      if !any then
        logInfo m!"LOCAL TERMINAL (visible edges only) {root}: {path.reverse}"
    logInfo m!"LOCAL VISITED {root}: {i}"
  for root in externalRoots.toArray do
    let mut pending : Array (Name × List Name) := #[(root, [root])]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < pending.size && i < 2000 do
      let (n, path) := pending[i]!
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      if n == `Classical.choice then
        logInfo m!"CHOICE PATH {root}: {path.reverse}"
        continue
      let mut any := false
      for d in deps env n do
        if seen.contains d then continue
        let usesChoice ← match choiceCache.find? d with
          | some b => pure b
          | none => do
            let b := (← Lean.collectAxioms d).contains `Classical.choice
            choiceCache := choiceCache.insert d b
            pure b
        if usesChoice then
          any := true
          pending := pending.push (d, d :: path)
      if !any then
        logInfo m!"EXTERNAL TERMINAL {root}: {path.reverse}"
    logInfo m!"EXTERNAL VISITED {root}: {i} / {pending.size}"
  logInfo m!"EXACT AXIOM INVENTORY: {roots.size - mismatches.size}/{roots.size} matched"
  for (root, axs) in mismatches do
    let expected := if root == ``ComputationalPaths.Path.QuotientPathInduction.groupoid_fragment_not_total
      then #[`propext] else #[`propext, `Quot.sound]
    logError m!"EXACT AXIOM MISMATCH: {root}: {axs.toList} (expected {expected.toList})"
