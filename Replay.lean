import Lean
import Lean.Replay

/-! Load compiled declarations as data, separately import just the external
dependencies, then check every new constant and its axiom closure. -/
open Lean

def belongs (m : Name) : Bool := (`SplitNine).isPrefixOf m

def insist (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{ module := `SplitNine }] {} 0
  let mut required : Array Import := #[]
  let mut content : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut nTheorems := 0
  let mut repeats := 0
  for m in project.header.moduleNames, part in project.header.moduleData do
    unless belongs m do continue
    IO.println s!"Module {m} ({part.constants.size} entries)"
    count := count + 1
    for dep in part.imports do
      if !belongs dep.module && !required.any (·.module == dep.module) then
        required := required.push dep
    for c in part.constants do
      let n := c.name
      insist (!c.isUnsafe && !c.isPartial) s!"Unsafe or partial {n}"
      match c with
      | .axiomInfo _ => throw (IO.userError s!"Axiom in project {n}")
      | _ => pure ()
      if let some other := content[n]? then
        match other, c with
        | .thmInfo t, .thmInfo u =>
          insist (t.levelParams == u.levelParams && t.type == u.type &&
            t.value == u.value && t.all == u.all) s!"Mismatched repeat {n}"
          repeats := repeats + 1
          IO.println s!"Identical theorem {n}"
        | _, _ => throw (IO.userError s!"Unexpected repeat {n}")
      else
        content := content.insert n c
        if let .thmInfo _ := c then nTheorems := nTheorems + 1
  insist (nTheorems > 0 && count > 0) "Empty"
  let clean ← importModules required {} 0
  insist (!clean.header.moduleNames.any belongs) "Project leaked into base"
  for (n, _) in content do insist (!clean.contains n) s!"Already declared {n}"
  IO.println s!"Start replay over {required.map (·.module)}"
  let verified ← clean.replay content
  let mut names := #[]
  for (n, _) in content do
    insist (verified.contains n) s!"Not replayed {n}"
    names := names.push n
  let act : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, trace) := (act.run verified).run {}
  for a in trace.axioms do
    insist (#[`Classical.choice, `Quot.sound, `propext].contains a) s!"Forbidden axiom {a}"
  IO.println s!"PASS transitive axioms after replay {trace.axioms}"
  IO.println s!"PASS kernel replay {count} modules {names.size} declarations {nTheorems} theorems {repeats} identical repeats"
