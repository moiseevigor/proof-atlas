-- The test runner prepends the traversal functions from ReplayInputs.lean.
def theoremAt (file name : String) : IO TheoremVal := do
  let (data, _) ← readModuleData file
  let some i := data.constNames.idxOf? name.toName | throw (IO.userError name)
  let .thmInfo info := data.constants[i]! | throw (IO.userError name)
  return info

-- Walk native expression occurrences in constructor order. A binder introduced
-- inside an argument cannot be supplied by the surrounding proof.
abbrev RefCounts := Array (String × String × Nat)

partial def countOuter (e : Expr) (path : String) (scope : List String) (depth : Nat)
    (acc : RefCounts) : IO RefCounts := do
  if !e.hasLooseBVars then return acc
  match e with
  | .bvar i =>
    if i < depth then return acc
    let some binder := scope[i-depth]? | throw (IO.userError "unbound inner reference")
    let some k := acc.findIdx? (fun row => row.1 == binder)
      | return acc.push (binder, path, 1)
    return acc.modify k (fun (b,p,n) => (b,p,n+1))
  | .app f x =>
    let a ← countOuter f (path ++ "/fn") scope depth acc
    countOuter x (path ++ "/arg") scope depth a
  | .lam _ d b _ | .forallE _ d b _ =>
    let a ← countOuter d (path ++ "/domain") scope depth acc
    countOuter b (path ++ "/body") scope (depth+1) a
  | .letE _ t v b _ =>
    let a ← countOuter t (path ++ "/type") scope depth acc
    let a ← countOuter v (path ++ "/value") scope depth a
    countOuter b (path ++ "/body") scope (depth+1) a
  | .proj _ _ x | .mdata _ x => countOuter x (path ++ "/expr") scope depth acc
  | _ => return acc

def scopeAt (path : String) : List String :=
  let parts := path.splitOn "/"
  (parts.zipIdx.filterMap fun (port,j) =>
    if port == "body" then some (String.intercalate "/" (parts.take j)) else none).reverse

def encodeRefs (found : RefCounts) : String :=
  String.intercalate ";" (found.toList.map fun (b,p,n) => s!"{b},{p},{n}")

def verifyDefinitions (caller : TheoremVal) (roots : Array String) (encoded : String) : IO Unit := do
  let mut expected : Std.HashMap String String := {}
  unless encoded.isEmpty do
    for entry in encoded.splitOn "#" do
      let [key, refs] := entry.splitOn "=" | throw (IO.userError "bad local entry")
      if expected.contains key then throw (IO.userError "duplicate local entry")
      expected := expected.insert key refs
  let mut pending := roots
  let mut visited : Std.HashSet String := {}
  while !pending.isEmpty do
    let binder := pending.back!
    pending := pending.pop
    if visited.contains binder then continue
    visited := visited.insert binder
    let .letE _ _ value _ _ ← atRoute caller binder | continue
    let some refs := expected[binder]? | throw (IO.userError "missing local definition")
    expected := expected.erase binder
    let found ← countOuter value (binder ++ "/value") (scopeAt binder) 0 #[]
    unless encodeRefs found == refs do throw (IO.userError s!"different local references at {binder}")
    pending := pending ++ found.map (·.1)
  unless expected.isEmpty do throw (IO.userError "unreachable local definition")

def verifyCall (caller callee : TheoremVal) (path : String) (rows : Array String)
    (remaining : Bool) (extra : List String) (definitions : String) : IO Unit := do
  let ports := path.splitOn "/"
  let n := (ports.reverse.takeWhile (· == "fn")).length
  let root := String.intercalate "/" (ports.take (ports.length-n))
  let call ← atRoute caller root
  let args := call.getAppArgs
  unless call.getAppFn.isConstOf callee.name && n == args.size && n == rows.size + extra.length do
    throw (IO.userError s!"wrong head or arity at {path}")
  let mut t := callee.type
  let mut domain := "type"
  let mut roots := #[]
  for i in [:n+1] do
    while t.isLet || t.isMData do
      if t.isLet then
        t := t.letBody!
        domain := domain ++ "/body"
      else
        t := t.mdataExpr!
        domain := domain ++ "/expr"
    if i == rows.size && remaining != t.isForall then throw (IO.userError "wrong residual type")
    if i == n then break
    let route := root ++ String.join (List.replicate (n-i-1) "/fn") ++ "/arg"
    unless (← atRoute caller route) == args[i]! do throw (IO.userError "argument differs")
    if i >= rows.size then
      unless !t.isForall && extra[i-rows.size]! == route do throw (IO.userError "wrong trailing argument")
      continue
    let [name, expected, arg, localPath, refs] := rows[i]!.splitOn "|"
      | throw (IO.userError "bad argument row")
    unless t.isForall && t.bindingName!.toString == name && expected == domain ++ "/domain" &&
        (← atRoute callee expected) == t.bindingDomain! && route == arg do
      throw (IO.userError s!"different input {name} at {expected}")
    if let .bvar level := args[i]! then
      let binders := ((arg.splitOn "/").zipIdx.filterMap fun (port,j) =>
        if port == "body" then some j else none).reverse
      let some depth := binders[level]? | throw (IO.userError "unbound argument")
      unless String.intercalate "/" ((arg.splitOn "/").take depth) == localPath do
        throw (IO.userError "wrong binder")
      roots := roots.push localPath
      unless refs.isEmpty do throw (IO.userError "duplicate variable record")
    else
      unless localPath.isEmpty do throw (IO.userError "not a bound variable")
      let found ← countOuter args[i]! arg (scopeAt arg) 0 #[]
      roots := roots ++ found.map (·.1)
      let actual := encodeRefs found
      unless actual == refs do throw (IO.userError s!"different outer references at {arg}")
    t := t.bindingBody!
    domain := domain ++ "/body"

  verifyDefinitions caller roots definitions

def main : IO Unit := do
  let mut count := 0
  let lines ← IO.FS.lines "calls.tsv"
  for line in lines do
    let f :: a :: g :: b :: path :: remaining :: extra :: definitions :: rows := line.splitOn "\t"
      | throw (IO.userError "bad call")
    let caller ← theoremAt f a
    let callee ← theoremAt g b
    verifyCall caller callee path rows.toArray (remaining == "1") (if extra.isEmpty then [] else extra.splitOn "|") definitions
    count := count + rows.length
  IO.println s!"{lines.size} references and {count} arguments matched native expressions"
