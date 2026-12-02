import Lean.Replay

open Lean

/-- Recheck the compiled declarations over the pristine Lean libraries imported
by the project, including the implicit Init prelude. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Packing}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  for (name, info) in project.constants.toList do
    unless base.contains name do
      if let .axiomInfo _ := info then
        throw <| IO.userError s!"Unexpected project axiom: {name}"
      if !info.isUnsafe && !info.isPartial then
        declarations := declarations.insert name info
  let checked ← Environment.replay declarations base
  for name in [`Packing.integer_density, `Packing.integer_attainment,
               `Packing.periodic_interface, `Packing.integer_critical] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing checked theorem: {name}"
  IO.println s!"Kernel replay passed for {declarations.size} safe, total project declarations."
  IO.println "Fresh base: Init and Std. Project axioms: 0. All four selected theorems present."
