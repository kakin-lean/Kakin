/-
Copyright (c) 2026 Eduardo Nava Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava Hernandez
-/
import Lean

/-!
# Axiom check

Run with `lake env lean --run scripts/CheckAxioms.lean`. Imports the `Kakin` library, collects the
axioms used by every declaration defined in a `Kakin` module, and exits with code 1 if any of them
is not one of the three standard axioms. `sorry` shows up here as `sorryAx`, and a new `axiom`
declaration shows up under its own name, so both make the check fail.
-/

open Lean

/-- The axioms a declaration of the library may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The root module of the library; only declarations from modules below it are checked. -/
def libraryRoot : Name := `Kakin

/-- Whether the declaration `n` was defined in a module of the library. -/
def isLibraryDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => libraryRoot.isPrefixOf env.header.moduleNames[idx.toNat]!
  | none => false

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := libraryRoot }] {}
  let decls := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    if !n.isInternal && isLibraryDecl env n then acc.push n else acc
  let check : CoreM (Array (Name × Array Name)) := decls.filterMapM fun n => do
    let bad := (← collectAxioms n).filter (· ∉ standardAxioms)
    return if bad.isEmpty then none else some (n, bad)
  let (offenders, _) ← check.toIO { fileName := "<axiom check>", fileMap := default } { env }
  for (n, bad) in offenders do
    IO.eprintln s!"{n} uses non-standard axioms: {bad.toList}"
  IO.println s!"Checked {decls.size} declarations; {offenders.size} use non-standard axioms."
  return if offenders.isEmpty then 0 else 1
