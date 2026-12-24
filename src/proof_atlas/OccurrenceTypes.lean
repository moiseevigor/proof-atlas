-- Appended to the shared AtlasLibrary exporter definitions by occurrence_types.py.
open Lean Meta AtlasLibrary
namespace AtlasOccurrence

def kernelType (e : Expr) : MetaM Expr := do
  let .ok t := Kernel.check (← getEnv) (← getLCtx) e | throwError "kernel rejected expression"
  return t

def reduce (e : Expr) : MetaM Expr := do
  let .ok t := Kernel.whnf (← getEnv) (← getLCtx) e | throwError "kernel reduction failed"
  return t

def checkDomain (d : Expr) : MetaM Unit := do
  unless (← reduce (← kernelType d)).isSort do throwError "invalid binder type"

def agree (t u : Expr) : MetaM Unit := do
  unless (Kernel.isDefEq (← getEnv) (← getLCtx) t u).toOption == some true do
    throwError "kernel type mismatch"

partial def visit (e : Expr) (steps : List String) (path : String)
    (locals : Array (Expr × String)) (expected : Option Expr := none) : MetaM Json := do
  match steps with
  | [] =>
    let t ← kernelType e
    let mut fields := [("route", str path), ("expression", str (← ppExpr e).pretty),
      ("type", str (← ppExpr t).pretty), ("scope", toJson (locals.map Prod.snd))]
    if e.isFVar then
      let some (_, owner) := locals.find? (fun p => p.1 == e) | throwError "unknown local"
      fields := ("binder", str owner) :: fields
    if let some d := expected then
      agree t d
      fields := ("expected", str (← ppExpr d).pretty) :: fields
    return obj fields
  | port :: rest =>
    let target := path ++ "/" ++ port
    let next := fun x => visit x rest target locals
    match e, port with
    | .app f _, "fn" => next f
    | .app f a, "arg" =>
      if rest.isEmpty then
        let .forallE _ d _ _ ← reduce (← kernelType f) | throwError "expected function"
        let _ ← kernelType e
        visit a rest target locals (some d)
      else next a
    | .lam _ d _ _, "domain" | .forallE _ d _ _, "domain" => next d
    | .lam n d b bi, "body" | .forallE n d b bi, "body" =>
      checkDomain d
      withLocalDecl n bi d fun x => visit (b.instantiate1 x) rest target (locals.push (x,path))
    | .letE _ t _ _ _, "type" => next t
    | .letE _ _ v _ _, "value" => next v
    | .letE n t v b nd, "body" =>
      checkDomain t
      agree (← kernelType v) t
      withLetDecl n t v (fun x => visit (b.instantiate1 x) rest target (locals.push (x,path))) nd
    | .mdata _ x, "expr" | .proj _ _ x, "expr" => next x
    | _, _ => throwError "invalid port {port}"

run_meta do
  let moduleName :: decl :: routes := (← IO.FS.lines "positions.txt").toList | throwError "missing inputs"
  let env ← getEnv
  let some i := env.getModuleIdxFor? decl.toName | throwError "unknown declaration"
  unless env.header.moduleNames[i]! == moduleName.toName do throwError "wrong owner"
  let .thmInfo info ← getConstInfo decl.toName | throwError "expected theorem"
  let (a,t) := intern info.type {}
  let (b,t) := intern info.value t
  let packet := obj [("name",str decl),("type",nat a),("value",nat b),("kind",toJson t.kind),
    ("children",toJson t.children),("payloads",toJson t.payloads),("expanded",toJson (t.expanded.map toString))]
  IO.FS.writeFile "imported.json" packet.compress
  let mut rows := #[]
  for route in routes do
    let root :: rest := route.splitOn "/" | throwError "empty route"
    unless root == "type" || root == "value" do throwError "unexpected root"
    rows := rows.push (← visit (if root == "type" then info.type else info.value) rest root #[])
  IO.FS.writeFile "types.json" (toJson rows).compress
end AtlasOccurrence
