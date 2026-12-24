import Lean
-- ATLAS_IMPORTS

open Lean Meta
namespace AtlasAxiomRoutes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_meta do
  let env ← getEnv
  let output ← IO.FS.Handle.mk "axiom-routes.jsonl" .write
  for line in ← IO.FS.lines "axiom-routes.tsv" do
    let [modName, declName] := line.splitOn "\t" | throwError "bad declaration record"
    let name := declName.toName
    let some idx := env.getModuleIdxFor? name | throwError "missing declaration {name}"
    unless env.header.moduleNames[idx]! == modName.toName do throwError "wrong owner for {name}"
    let .thmInfo info ← getConstInfo name | throwError "expected theorem {name}"
    let axioms ← collectAxioms name
    let mut roots := #[]
    for e in #[info.type, info.value] do
      let mut refs := #[]
      for c in e.getUsedConstants do
        let deps ← collectAxioms c
        refs := refs.push (c.toString, deps.map Name.toString)
      roots := roots.push refs
    output.putStrLn (toJson (declName, axioms.map Name.toString, roots)).compress

end AtlasAxiomRoutes
