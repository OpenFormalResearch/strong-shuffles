module

import Lean.Replay

/-!
# Serial replay from external dependencies alone

No project module is imported into the initial kernel. Each private
constant table is read separately. The growing kernel is allowed to
contain only external imports and the preceding replayed modules.
-/

set_option autoImplicit false
set_option warningAsError true
open Lean

private def readLocal (mod : Name) : IO (Array Import × ModuleData) := do
  let base ← findOLean mod
  let paths := #[base, OLeanLevel.server.adjustFileName base,
    OLeanLevel.private.adjustFileName base]
  for path in paths do
    unless ← path.pathExists do throw <| IO.userError s!"missing module data: {path}"
  let parts ← readModuleDataParts paths
  unless parts.size == 3 do throw <| IO.userError s!"incomplete module: {mod}"
  let some first := parts[0]? | throw <| IO.userError s!"no module header: {mod}"
  let some last := parts[2]? | throw <| IO.userError s!"no private data: {mod}"
  unless last.1.constants.size ≥ first.1.constants.size do
    throw <| IO.userError s!"incomplete private view: {mod}"
  return (first.1.imports, last.1)

private def implementation (_ _ : Name) : Bool := false

public def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "no module names supplied"
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let mut external : NameSet := {}
  let mut seen : NameSet := {}
  let mut data : Array ModuleData := #[]
  for m in mods do
    if seen.contains m then throw <| IO.userError s!"duplicate local module: {m}"
    let (imports, priv) ← readLocal m
    for i in imports do
      let n := i.module
      if mods.contains n then
        unless seen.contains n do throw <| IO.userError s!"out-of-order import: {m} → {n}"
      else
        unless Name.isPrefixOf `Mathlib n || Name.isPrefixOf `Init n do
          throw <| IO.userError s!"unlisted local or external import: {m} → {n}"
        external := external.insert n
    data := data.push priv
    seen := seen.insert m
  let roots := external.toArray.qsort Name.lt
  let env ← importModules (roots.map fun m ↦ {module := m}) {} (level := .private)
  for m in mods do
    if (env.getModuleIdx? m).isSome then
      throw <| IO.userError s!"local module in trust base: {m}"
  IO.println s!"BASE\t{roots.size}\t{env.header.moduleData.size}"
  let mut kernel := env.toKernelEnv
  let mut total := 0
  let mut extras := 0
  for m in mods, md in data do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        unless implementation m ci.name do
          throw <| IO.userError s!"unreplayable constant: {m} {ci.name}"
        IO.println s!"IMPLEMENTATION\t{m}\t{ci.name}"
        extras := extras + 1
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"local axiom: {m} {ci.name}"
      if (kernel.find? ci.name).isSome || decls.contains ci.name then
        throw <| IO.userError s!"duplicate declaration: {m} {ci.name}"
      decls := decls.insert ci.name ci
    kernel ← kernel.replay decls
    for ci in md.constants do
      if implementation m ci.name then
        if (kernel.find? ci.name).isSome then
          throw <| IO.userError s!"implementation in replay kernel: {m} {ci.name}"
        continue
      for dep in ci.getUsedConstantsAsSet do
        unless (kernel.find? dep).isSome do
          throw <| IO.userError s!"missing dependency in replay kernel: {m} {ci.name} → {dep}"
      unless kernel.find? ci.name == some ci do
        throw <| IO.userError s!"kernel replay mismatch: {m} {ci.name}"
    total := total + decls.size
    IO.println s!"REPLAY\t{m}\t{decls.size}"
  IO.println s!"PASS\t{mods.size}\t{total}\t{extras}"
