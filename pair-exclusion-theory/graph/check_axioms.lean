/-
Fails if any constant in the PairExclusion library depends on an axiom outside the
three standard ones. Run after `lake build`, from lean/PairExclusion:

  lake env lean ../../graph/check_axioms.lean
-/
import PairExclusion
open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env <- getEnv
  let names := env.constants.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some i =>
      if (`PairExclusion).isPrefixOf env.header.moduleNames[i.toNat]! then acc.push c else acc
    | none => acc
  if names.size == 0 then throwError "no PairExclusion constants found"
  let mut bad : Array MessageData := #[]
  for c in names do
    for a in (<- liftCoreM (collectAxioms c)) do
      unless allowed.contains a do bad := bad.push m!"{c} uses {a}"
  unless bad.isEmpty do throwError "AXIOM_CHECK_FAIL: {bad}"
  logInfo m!"AXIOM_CHECK_PASS: {names.size} constants use only {allowed}"
