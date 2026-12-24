import Lean
import «ATLAS_MODULE»

open Lean Meta

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_meta do
  let env ← getEnv
  let wanted ← IO.FS.lines "wanted.txt"
  let names := Std.HashSet.ofArray wanted
  let output ← IO.FS.Handle.mk "details.jsonl" .write
  let mut seen : NameSet := {}
  for line in ← IO.FS.lines "callers.tsv" do
    let [modName, declName] := line.splitOn "\t" | throwError "bad declaration record"
    let some idx := env.getModuleIdxFor? declName.toName | throwError "missing {declName}"
    unless env.header.moduleNames[idx]! == modName.toName do throwError "wrong owner for {declName}"
    let .thmInfo info ← getConstInfo declName.toName | throwError "expected theorem {declName}"
    for name in info.type.getUsedConstants ++ info.value.getUsedConstants do
      if seen.contains name || !names.contains name.toString then continue
      seen := seen.insert name
      let some i := env.getModuleIdxFor? name | throwError "missing {name}"
      let ci ← getConstInfo name
      let ranges ← findDeclarationRangesCore? name
      let loc := ranges.map fun r => #[r.selectionRange.pos.line, r.selectionRange.pos.column,
        r.selectionRange.endPos.line, r.selectionRange.endPos.column]
      output.putStrLn (Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson env.header.moduleNames[i]!.toString),
        ("internal", toJson (privateToUserName name).isInternalDetail),
        ("selection", toJson loc),
        ("statement", toJson (← ppExpr ci.type).pretty)]).compress
