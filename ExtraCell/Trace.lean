import Lean
open Lean

-- Read-only inspection of named theorem dependencies, separate from the proof modules.
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `T2Cell}] {} 0
  for nm in args do
    let root := nm.toName
    let some ci := env.find? root | throw (IO.userError s!"missing {root}")
    let some body := ci.value? (allowOpaque := true) | throw (IO.userError s!"no body {root}")
    let mut done : NameSet := {}
    let mut todo := body.getUsedConstants.toList
    while !todo.isEmpty do
      let p := todo.head!
      todo := todo.tail!
      if done.contains p then continue
      done := done.insert p
      let some decl := env.find? p | throw (IO.userError s!"unknown {p}")
      if let .thmInfo _ := decl then
        IO.println s!"THEOREM {root} {p}"
      if root.isPrefixOf p then
        if let some val := decl.value? (allowOpaque := true) then
          todo := val.getUsedConstants.toList ++ todo
    IO.println s!"SCAN {root} {done.size}"
