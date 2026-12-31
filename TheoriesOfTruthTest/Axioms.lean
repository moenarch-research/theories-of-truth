/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TheoriesOfTruth
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Every declaration of the library uses at most Lean's three standard axioms. In particular
none depends on `sorry`, on `native_decide`, or on an axiom declared here. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut errors : Array MessageData := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `TheoriesOfTruth do continue
    for name in data.constNames do
      checked := checked + 1
      let extra := (← liftCoreM (collectAxioms name)).filter (!standard.contains ·)
      unless extra.isEmpty do errors := errors.push m!"{name} uses {extra.toList}"
  if checked == 0 then throwError "no declaration of TheoriesOfTruth was found"
  unless errors.isEmpty do throwError MessageData.joinSep errors.toList "\n"
  logInfo m!"checked {checked} declarations of TheoriesOfTruth"
