import Lean

open Lean

-- Read only the objects staged by replay. Keep the region alive while reading its constants.
def main : IO Unit := do
  for file in ← IO.FS.lines "helpers.txt" do
    let (data, _region) ← readModuleData file
    let mut names := #[]
    for c in data.constants do
      match c with
      | .thmInfo info => names := names.push (info.name.toString, "theorem")
      | .axiomInfo info => names := names.push (info.name.toString, "axiom")
      | _ => pure ()
    IO.println (toJson names).compress
