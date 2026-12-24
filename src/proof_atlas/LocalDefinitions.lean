import Export

open Lean AtlasLibrary
set_option maxHeartbeats 0

-- Inspect ordinary definitions in the staged local objects. Keep the region alive while exporting.
run_meta do
  for file in ← IO.FS.lines "definitions.txt" do
    let (data, _region) ← readModuleData file
    for c in data.constants do
      if let .defnInfo info := c then
        let (a,t) := intern info.type {}
        let (b,t) := intern info.value t
        let packet := obj [("file", str file), ("name", str info.name.toString),
          ("nameParts", toJson (nameParts info.name)),
          ("universes", toJson (info.levelParams.map nameParts)),
          ("type",nat a), ("value",nat b), ("kind",toJson t.kind),
          ("children",toJson t.children), ("payloads",toJson t.payloads)]
        IO.println packet.compress
