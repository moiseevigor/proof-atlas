import Export

open Lean AtlasLibrary

set_option maxHeartbeats 0

-- Use the native name from the module, including numerical private-name components.
run_meta do
  for line in ← IO.FS.lines "extra.tsv" do
    let [file,decl,output] := line.splitOn "\t" | throwError "bad request"
    let (data,_region) ← readModuleData file
    let some i := data.constNames.findIdx? (fun n => n.toString == decl) | throwError "missing {decl}"
    let .thmInfo info := data.constants[i]! | throwError "expected theorem {decl}"
    let (a,t) := intern info.type {}
    let (b,t) := intern info.value t
    let packet := obj [("name",str decl),("type",nat a),("value",nat b),("kind",toJson t.kind),
      ("children",toJson t.children),("payloads",toJson t.payloads),("expanded",toJson (t.expanded.map toString))]
    IO.FS.writeFile output packet.compress
