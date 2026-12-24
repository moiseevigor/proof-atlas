import Lean

open Lean

-- Local substitution from se2/pyramid/InputPairs.lean.
partial def expandLocal (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .letE _ _ value body _ => some (expandLocal (body.instantiate1 value))
    | _ => none

-- Replay the routes on native module expressions. Fresh variables for skipped
-- lets prevent capture. This check compares expressions, not whole proofs.
def step (e : Expr) (port : String) : IO Expr := do
  match e, port with
  | .app f _, "fn" => return f
  | .app _ a, "arg" => return a
  | .lam _ d _ _, "domain" | .forallE _ d _ _, "domain" => return d
  | .lam _ _ b _, "body" | .forallE _ _ b _, "body" | .letE _ _ _ b _, "body" => return b
  | .letE _ t _ _ _, "type" => return t
  | .letE _ _ v _ _, "value" => return v
  | .mdata _ x, "expr" | .proj _ _ x, "expr" => return x
  | _, _ => throw (IO.userError s!"unexpected port {port}")

def checkUse (binder : Expr) (path usePath : String) : IO Unit := do
  unless usePath.startsWith (path ++ "/body/") || usePath == path ++ "/body" do
    throw (IO.userError "reference outside binder")
  let mut e := binder.bindingBody!
  let mut depth := 0
  for port in (usePath.splitOn "/").drop ((path.splitOn "/").length + 1) do
    e ← step e port
    if port == "body" then depth := depth + 1
  unless e == mkBVar depth do throw (IO.userError "reference points elsewhere")

def atRoute (info : TheoremVal) (path : String) : IO Expr := do
  let root :: ports := path.splitOn "/" | throw (IO.userError "empty route")
  unless root == "type" || root == "value" do throw (IO.userError "bad route")
  let mut e := if root == "type" then info.type else info.value
  for port in ports do e ← step e port
  return e

def checkResult (data : ModuleData) (info : TheoremVal) (a b : Expr)
    (left right : Array Expr) (path link : String) : IO Unit := do
  let [_,stmt,proof,head,name,arity,count,target,equality,transported] := link.splitOn ","
    | throw (IO.userError "bad result record")
  let mut value := b
  let mut route := path
  let mut locals := right
  if value.isAppOfArity ``Exists.casesOn 5 && proof.startsWith (route ++ "/arg/body/body") then
    let args := value.getAppArgs
    let branch := args[4]!
    unless args[2]!.isLambda && branch.isLambda && branch.bindingBody!.isLambda &&
        args[2]!.bindingBody!.consumeMData.instantiateRev (locals.push (mkFVar ⟨`caseProof⟩)) ==
          a.instantiateRev left do
      throw (IO.userError "unexpected residual existential branch")
    locals := (locals.push (mkFVar ⟨`witness⟩)).push (mkFVar ⟨`property⟩)
    value := branch.bindingBody!.bindingBody!
    route := route ++ "/arg/body/body"
  while value.isLet do
    locals := locals.push (mkFVar ⟨Name.num `localInput locals.size⟩)
    value := value.letBody!
    route := route ++ "/body"
  let mut tail := a
  let mut n := 0
  while tail.isForall do
    n := n+1
    tail := tail.bindingBody!
  unless n > 0 && toString n == count && proof == route &&
      stmt == "type" ++ String.join (List.replicate left.size "/body") &&
      (← atRoute info stmt) == a && (← atRoute info proof) == value do
    throw (IO.userError "wrong residual statement or proof")
  let args := value.getAppArgs
  let .const decl _ := value.getAppFn | throw (IO.userError "missing constant")
  unless decl.toString == name && toString args.size == arity &&
      head == proof ++ String.join (List.replicate args.size "/fn") &&
      (← atRoute info head) == value.getAppFn do throw (IO.userError "wrong result head")
  if args.isEmpty then
    let some h := data.constNames.idxOf? decl | throw (IO.userError "missing helper")
    let .thmInfo helper := data.constants[h]! | throw (IO.userError "expected theorem")
    unless helper.type == a && left.isEmpty do throw (IO.userError "helper type mismatch")
    IO.println s!"{name}: complete helper type matched"
  else if !target.isEmpty then
    unless (decl == ``Eq.mp || decl == ``Eq.mpr) && args.size == 4 do
      throw (IO.userError "unexpected transport")
    let dst := args[if decl == ``Eq.mp then 1 else 0]!.consumeMData
    unless dst.instantiateRev locals == a.instantiateRev left && (← atRoute info target) == dst &&
        (← atRoute info equality) == args[2]! && (← atRoute info transported) == args[3]! do
      throw (IO.userError "wrong transport path or type")
    IO.println s!"{name}: transport target and operands matched"
  IO.println s!"{info.name}: {n} remaining inputs, {name} with {arity} arguments"

def replay (data : ModuleData) (info : TheoremVal) (links : Array String) : IO Unit := do
  let mut a := info.type
  let mut b := info.value
  unless !a.hasFVar && !b.hasFVar do throw (IO.userError "unexpected free variables")
  let mut left : Array Expr := #[]
  let mut right : Array Expr := #[]
  let mut path := "value"
  let mut expanded := 0
  for link in links do
    if link.startsWith "let-stop," then
      unless a.isLet && link == links.back! do throw (IO.userError "expected final local mismatch")
      if let .letE _ u w _ _ := b then
        if a.letType!.instantiateRev left == u.instantiateRev right &&
            a.letValue!.instantiateRev left == w.instantiateRev right then
          throw (IO.userError "matching local incorrectly rejected")
      let mut route := "type" ++ String.join (List.replicate left.size "/body")
      let mut residual := #[]
      while a.isForall || a.isLet do
        if a.isForall then
          residual := residual.push (route ++ "/domain")
          a := a.bindingBody!
        else a := a.letBody!
        route := route ++ "/body"
      unless residual.toList == (link.splitOn ",").drop 1 do throw (IO.userError "different residual inputs")
      IO.println s!"{info.name}: statement local unmatched, {residual.size} inputs unresolved"
      return
    while a.isLet do
      let .letE _ t v body _ := a | throw (IO.userError "missing statement let")
      let .letE _ u w inner _ := b | throw (IO.userError "missing proof let")
      unless t.instantiateRev left == u.instantiateRev right &&
          v.instantiateRev left == w.instantiateRev right do
        throw (IO.userError s!"different local definitions at {path}")
      let localVar := mkFVar ⟨Name.num `pairedDefinition left.size⟩
      left := left.push localVar
      right := right.push localVar
      a := body
      b := inner
      path := path ++ "/body"
    if link.startsWith "result," then
      checkResult data info a b left right path link
      return
    let [target,usePath] := link.splitOn "," | throw (IO.userError "invalid link")
    unless a.isForall do throw (IO.userError "missing forall")
    while path != target do
      if b.isLet then
        right := right.push (mkFVar ⟨Name.num `localInput right.size⟩)
        b := b.letBody!
        path := path ++ "/body"
      else if b.isAppOfArity ``Exists.casesOn 5 then
        let args := b.getAppArgs
        let motive := args[2]!
        let branch := args[4]!
        unless motive.isLambda && branch.isLambda && branch.bindingBody!.isLambda do
          throw (IO.userError "unexpected existential branch")
        let witness := mkFVar ⟨`caseProof⟩
        unless motive.bindingBody!.consumeMData.instantiateRev (right.push witness) == a.instantiateRev left do
          throw (IO.userError "case motive changed")
        right := (right.push (mkFVar ⟨`witness⟩)).push (mkFVar ⟨`property⟩)
        b := branch.bindingBody!.bindingBody!
        path := path ++ "/arg/body/body"
      else throw (IO.userError s!"cannot reach {target}")
    unless b.isLambda do throw (IO.userError s!"missing lambda at {path}")
    let d := a.bindingDomain!.instantiateRev left
    let e := b.bindingDomain!.instantiateRev right
    if d != e then
      unless expandLocal d == expandLocal e do
        throw (IO.userError s!"input type mismatch at {path}")
      expanded := expanded + 1
    if !usePath.isEmpty then checkUse b path usePath
    else
      if b.bindingBody!.hasLooseBVar 0 then throw (IO.userError s!"unreported reference at {path}")
      IO.println s!"{info.name}: no explicit occurrence of {a.bindingName!} at {path}"
    let x := mkFVar ⟨Name.num `input left.size⟩
    left := left.push x
    right := right.push x
    a := a.bindingBody!
    b := b.bindingBody!
    path := path ++ "/body"
  if expanded > 0 then IO.println s!"Local substitution required for {expanded} input types"
  unless !a.isForall do throw (IO.userError "incomplete input list")

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected manifest")
  let mut cache : Option (String × ModuleData × CompactedRegion) := none
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let module :: name :: links := line.splitOn "\t" | throw (IO.userError "invalid row")
    if cache.map (·.1) != some module then cache := some (module, ← readModuleData module)
    let some (_, data, _) := cache | throw (IO.userError "module")
    let some i := data.constNames.idxOf? name.toName | throw (IO.userError name)
    let .thmInfo info := data.constants[i]! | throw (IO.userError name)
    replay data info links.toArray
    if !(links.any fun s => s.startsWith "result," || s.startsWith "let-stop,") then IO.println s!"{name}: {links.length} native input types and recorded first uses matched"
