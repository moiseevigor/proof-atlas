-- Prefix with step, atRoute and checkUse from ReplayInputs.lean.
def main : IO Unit := do
  let mut terms : Std.HashMap String TheoremVal := {}
  for file in (← IO.FS.lines "files.txt") do
    let (data, _) ← readModuleData file
    for c in data.constants do
      if let .thmInfo info := c then
        terms := terms.insert (file ++ ":" ++ info.name.toString) info
  let mut count := 0
  for line in (← IO.FS.lines "shared.tsv") do
    let [a,b,binder,head,arg,domain,proof,first] := line.splitOn "\t"
      | throw (IO.userError "bad request")
    let some caller := terms[a]? | throw (IO.userError a)
    let some callee := terms[b]? | throw (IO.userError b)
    unless (← atRoute caller head).isConstOf callee.name do throw (IO.userError "wrong target")
    let .bvar level ← atRoute caller arg | throw (IO.userError "not a direct variable")
    let path := arg.splitOn "/"
    let scope := (path.zipIdx.filterMap fun (p,i) =>
      if p == "body" then some (String.intercalate "/" (path.take i)) else none).reverse
    unless scope[level]? == some binder do throw (IO.userError "different binder")
    let mut t := callee.type
    let mut route := "type"
    let mut h := head
    repeat
      if t.isLet then
        route := route ++ "/body"
        t := t.letBody!
      else if t.isMData then
        route := route ++ "/expr"
        t := t.mdataExpr!
      else
        unless t.isForall && h.endsWith "/fn" do throw (IO.userError "not applied")
        h := (h.dropEnd 3).toString
        if h ++ "/arg" == arg then break
        t := t.bindingBody!
        route := route ++ "/body"
    unless route ++ "/domain" == domain do throw (IO.userError "different domain")
    if !proof.isEmpty then
      let lam ← atRoute callee proof
      unless lam.isLambda do throw (IO.userError "expected lambda")
      if first.isEmpty then
        if lam.bindingBody!.hasLooseBVar 0 then throw (IO.userError "missed reference")
      else checkUse lam proof first
    count := count + 1
  IO.println s!"{count} native shared argument checks passed"
