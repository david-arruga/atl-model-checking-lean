import Lean
import ATLWeakGames

open Lean

namespace AuditGraph

def references (ci : ConstantInfo) : Array Name :=
  let typeRefs := ci.type.getUsedConstants
  match ci with
  | .inductInfo i => typeRefs ++ i.ctors.toArray
  | .thmInfo t => typeRefs ++ t.value.getUsedConstants
  | .defnInfo d => typeRefs ++ d.value.getUsedConstants
  | .opaqueInfo o => typeRefs ++ o.value.getUsedConstants
  | _ => typeRefs

abbrev ReverseEdges := Std.HashMap Name (Array Name)

def graph (env : Environment) (roots : Array Name) :
    Except String (ReverseEdges × Array Name) := do
  let mut edges : ReverseEdges := {}
  let mut axs := #[]
  let mut stack := roots
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if edges.contains x then continue
    let some ci := env.checked.get.find? x | throw s!"unresolved declaration: {x}"
    if let .axiomInfo _ := ci then axs := axs.push x
    let deps := references ci
    edges := edges.insert x deps
    stack := stack ++ deps
  let mut rev : ReverseEdges := {}
  for (x, deps) in edges do
    for y in deps do
      rev := rev.alter y fun prior => some ((prior.getD #[]).push x)
  return (rev, axs)

def callers (rev : ReverseEdges) (ax : Name) : Std.HashMap Name Name := Id.run do
  let mut next := ({} : Std.HashMap Name Name).insert ax ax
  let mut queue := #[ax]
  let mut i := 0
  while i < queue.size do
    let x := queue[i]!
    i := i + 1
    for y in rev.getD x #[] do
      if !next.contains y then
        next := next.insert y x
        queue := queue.push y
  return next

def route (next : Std.HashMap Name Name) (root : Name) : String := Id.run do
  let mut x := root
  let mut path := #[x]
  while next.contains x && next.getD x x != x do
    x := next.getD x x
    path := path.push x
  return String.intercalate " -> " (path.toList.map toString)

end AuditGraph
open AuditGraph

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let ns := "ATLWeakGames"
  let names ← IO.FS.readFile "docs/EXPECTED_AXIOMS.json"
  let .ok json := Json.parse names | throwError "expected JSON inventory"
  let .ok strings := fromJson? (α := Array String) json | throwError "expected names"
  let roots := strings.map String.toName
  let probes := #["CoalitionDirectory.Table.size_eq", "CoalitionDirectory.Table",
      "CoalitionDirectory.Table.mk", "CoalitionDirectory.Entry", "CoalitionDirectory.Entry.mk",
      "CoalitionCache.Table", "CoalitionCache.Table.mk", "CoalitionEnumeration.allTimed",
      "MixedRadixEnumeration.loop", "MixedRadix.decodeTimed"].map (fun s => (ns ++ "." ++ s).toName)
  let .ok (rev, axs) := graph env (roots ++ probes) | throwError "missing declaration"
  let reached := axs.map (fun x => (x, callers rev x))
  IO.println s!"AUDIT graph {ns}, roots {roots.size}, axioms {axs}"
  for root in probes do
    let some idx := env.getModuleIdxFor? root | throwError "not imported"
    let pos := env.header.moduleData[idx.toNat]!.constNames.idxOf root
    let direct := (reached.filter (fun t => t.2.contains root)).map Prod.fst
    let reported ← collectAxioms root
    IO.println s!"PROBE {root} index={pos} graph={direct} cached={reported}"
    if root == probes[0]! then
      for (ax, next) in reached do
        if next.contains root then IO.println s!"TRACE {ax} {route next root}"
  let mut count := 0
  for root in roots do
    let direct := ((reached.filter (fun t => t.2.contains root)).map Prod.fst).qsort Name.lt
    let reported := (← collectAxioms root).qsort Name.lt
    if direct != reported then
      IO.println s!"DIFF {root} graph={direct} cached={reported}"
      count := count + 1
  IO.println s!"AUDIT {ns} mismatches {count}"
