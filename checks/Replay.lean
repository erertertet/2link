import Lean.Replay

/-!
# Replay the proofs in an empty Lean kernel environment

Run `lake env lean --run checks/Replay.lean` after building the project.
Only the declarations needed for the two stated conclusions are replayed.
The ordinary signature checks live in `checks/SliceDependencies.lean`.
-/

open Lean

private def roots : List Name :=
  [`TwoLink.every_two_link_is_slice, `TwoLink.any_two_links_are_concordant]

private def collectProof (env : Environment) (targets : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := targets
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unexpected unsafe or partial declaration {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Axiom {n}"
    seen := seen.insert n ci
    if let .inductInfo i := ci then
      todo := i.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `TwoLink.Theorem}] {}
  let deps ← collectProof env roots
  IO.println s!"Collected {deps.size} declarations"
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay deps
  for n in roots do
    let some (.thmInfo t) := checked.find? n | throw <| IO.userError s!"Missing theorem {n}"
    unless some (.thmInfo t) == env.find? n do
      throw <| IO.userError s!"Theorem changed during replay {n}"
    IO.println s!"Replayed {n}"
