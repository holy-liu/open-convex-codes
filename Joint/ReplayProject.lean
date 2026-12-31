import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Sequential kernel replay of the project in dependency order.
The only initial imports are external libraries. For each plain project
object we add its safe, total declarations using Lean's own replay routine.
We also reject new axioms and direct references to the placeholder axiom.
-/

open Lean

private def failAudit {α} (text : String) : IO α :=
  throw (IO.userError text)

private def replayOne (env : Environment) (seen : NameSet) (mod : Name) :
    IO (Environment × Nat × Nat) := do
  if seen.contains mod then
    failAudit s!"duplicate input module {mod}"
  let path ← findOLean mod
  if ← (OLeanLevel.server.adjustFileName path).pathExists then
    failAudit s!"expected plain single-part object for {mod}"
  let (data, _) ← readModuleData path
  for i in data.imports do
    unless seen.contains i.module do
      failAudit s!"missing dependency {i.module} of {mod}"
  if data.constNames.size != data.constants.size then
    failAudit s!"inconsistent constant table in {mod}"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for name in data.constNames, c in data.constants do
    if name != c.name || decls.contains name then
      failAudit s!"inconsistent constant name {name} in {mod}"
    if let .axiomInfo _ := c then
      failAudit s!"local axiom {name} in {mod}"
    if c.getUsedConstantsAsSet.contains ``sorryAx then
      failAudit s!"placeholder dependency in {mod}, declaration {name}"
    if c.isUnsafe || c.isPartial then
      skipped := skipped + 1
      IO.println s!"excluded {mod} {name}"
    decls := decls.insert name c
  let checked ← env.replay decls
  for (_, c) in decls do
    if !c.isUnsafe && !c.isPartial && (checked.toKernelEnv.find? c.name).isNone then
      failAudit s!"missing replayed declaration {c.name} in {mod}"
  return (checked, decls.size - skipped, skipped)

private def checkModules (env : Environment) (mods : List Name) : IO Unit := do
  let mut seen : NameSet := {}
  for m in env.header.moduleNames do
    seen := seen.insert m
  let mut current := env
  let mut count := 0
  let mut skipped := 0
  for m in mods do
    let (next, n, k) ← replayOne current seen m
    seen := seen.insert m
    current := next
    count := count + n
    skipped := skipped + k
    IO.println s!"verified {m} {n} {k}"
    (← IO.getStdout).flush
  IO.println s!"verified {mods.length} modules, {count} safe entries, {skipped} unsafe or partial entries"

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    failAudit "expected a list of project modules in dependency order"
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := `Mathlib}, {module := `Std.Data.HashSet.Lemmas}]
  withImportModules imports {} fun env => checkModules env (args.map String.toName)
  return 0
