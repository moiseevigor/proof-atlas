import Lean

open Lean

-- Only theorem proof bodies in the digest-matched objects. No environment imports.
def main : IO Unit := do
  for file in ← IO.FS.lines "objects.txt" do
    let (data, _region) ← readModuleData file
    for c in data.constants do
      if let .thmInfo info := c then
        let refs := info.value.getUsedConstants.map (·.toString)
        IO.println (toJson (file, info.name.toString, refs)).compress
