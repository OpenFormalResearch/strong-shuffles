module

import all Lean.Util.CollectAxioms
import Lean

/-!
# Enumerate all kernel declarations in the private module view

The command takes actual module names, including import-only modules.
It reads private module data (including theorem proofs) and traverses
constant bodies with Lean's axiom collector. Imported axiom summaries
are deliberately disabled for this second check.
-/

set_option autoImplicit false
set_option warningAsError true
open Lean

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

private def allowed (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

public def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "no module names supplied"
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun mod ↦ {module := mod}) {} (level := .private)
  let kernel := env.toKernelEnv
  let mut rows : Array (Name × Name × String × Bool × Bool) := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | throw <| IO.userError s!"module unavailable: {mod}"
    let md := env.header.moduleData[idx.toNat]!
    unless md.constNames.size == md.constants.size do
      throw <| IO.userError s!"constant table mismatch: {mod}"
    IO.println s!"MODULE\t{mod}\t{md.constants.size}\t{md.extraConstNames.size}"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do throw <| IO.userError s!"constant name mismatch in {mod}"
      let some ci' := kernel.find? n
        | throw <| IO.userError s!"missing kernel entry: {mod} {n}"
      unless ci == ci' do throw <| IO.userError s!"kernel entry mismatch: {mod} {n}"
      if kind ci == "axiom" then throw <| IO.userError s!"local axiom: {mod} {n}"
      for dep in ci.getUsedConstantsAsSet do
        unless (kernel.find? dep).isSome do
          throw <| IO.userError s!"missing direct dependency: {mod} {n} → {dep}"
      rows := rows.push (mod, n, kind ci, isPrivateName n, ci.isUnsafe || ci.isPartial)
  let reports := CollectAxioms.runM env do
    rows.mapM fun row ↦ CollectAxioms.collectAndGet (fun _ _ ↦ none) row.2.1
  unless reports.size == rows.size do throw <| IO.userError "axiom report count mismatch"
  for (mod, n, k, priv, compilerOnly) in rows, axs in reports do
    unless axs.all allowed do throw <| IO.userError s!"unexpected axiom in {mod} {n}: {axs}"
    let names := String.intercalate "," (axs.toList.map fun a ↦ a.toString)
    IO.println s!"CONST\t{mod}\t{n}\t{k}\t{priv}\t{compilerOnly}\t{names}"
  IO.println s!"PASS\t{mods.size}\t{rows.size}"
