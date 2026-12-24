/- Included after the frozen exporter library by export_modules.py. -/
def proofModule (file : String) : IO (ModuleData × CompactedRegion) := do
  let header ← readModuleData file
  if !header.1.isModule then
    IO.println "module-layout single"
    return header
  IO.println "module-layout split"
  let server := file ++ ".server"
  let priv := file ++ ".private"
  for path in [server, priv] do
    unless ← System.FilePath.pathExists path do
      throw <| IO.userError s!"missing module part: {path}"
  let parts ← readModuleDataParts #[file, server, priv]
  let some proof := parts.back? | throw <| IO.userError s!"missing proof data: {file}"
  return proof
