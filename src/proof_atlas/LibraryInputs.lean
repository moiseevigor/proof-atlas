-- Classify the declarations in one imported environment. The caller provides
-- the imports and the same collect function as the self-contained source check.
set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_meta do
  let env ← getEnv
  let lines ← IO.FS.lines "roles.tsv"
  let output ← IO.FS.Handle.mk "roles.jsonl" .write
  for line in lines do
    let [modName, declName] := line.splitOn "\t" | throwError "bad declaration record"
    let name := declName.toName
    let some idx := env.getModuleIdxFor? name | throwError "missing declaration {name}"
    let owner := env.header.moduleNames[idx]!
    unless owner == modName.toName do throwError "wrong owner for {name}: {owner}"
    let .thmInfo info ← getConstInfo name | throwError "expected theorem {name}"
    let rows ← collect info.type "type"
    output.putStrLn (toJson rows).compress

end AtlasInputRoles
