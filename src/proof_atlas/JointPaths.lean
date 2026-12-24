import Lean
-- ATLAS_IMPORTS

open Lean Meta
namespace AtlasJoint
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Open binders on the occurrence route before interpreting the application.
partial def inspectCall (e : Expr) (steps : List String) (target : Name) (arity : Nat) :
    MetaM Json := do
  match steps with
  | [] =>
    let args := e.getAppArgs
    let mut f := e.getAppFn
    unless f.isConstOf target && args.size == arity do throwError "wrong target or arity for {target}"
    let mut rows := #[]
    for arg in args do
      let .forallE n expected _ bi ← whnf (← inferType f) | throwError "expected function"
      let actual ← inferType arg
      unless ← isDefEq expected actual do throwError "different argument type for {target}"
      rows := rows.push (Json.mkObj [
        ("binder", toJson n.toString), ("proposition", toJson (← isProp expected)),
        ("instance", toJson bi.isInstImplicit),
        ("expected", toJson (← ppExpr expected).pretty),
        ("actual", toJson (← ppExpr actual).pretty)])
      f := mkApp f arg
    return Json.mkObj [("arguments", toJson rows), ("result", toJson (← ppExpr (← inferType f)).pretty)]
  | port :: rest =>
    let next := fun x => inspectCall x rest target arity
    match e, port with
    | .app f _, "fn" => next f
    | .app _ a, "arg" => next a
    | .lam _ d _ _, "domain" | .forallE _ d _ _, "domain" => next d
    | .lam n d b bi, "body" | .forallE n d b bi, "body" =>
      withLocalDecl n bi d fun x => next (b.instantiate1 x)
    | .letE _ t _ _ _, "type" => next t
    | .letE _ _ v _ _, "value" => next v
    | .letE n t v b nd, "body" => withLetDecl n t v (fun x => next (b.instantiate1 x)) nd
    | .mdata _ x, "expr" | .proj _ _ x, "expr" => next x
    | _, _ => throwError "unexpected port {port}"

run_meta do
  let env ← getEnv
  let mut names : Std.HashMap String Name := {}
  let decls ← IO.FS.Handle.mk "checked.jsonl" .write
  for line in ← IO.FS.lines "theorems.tsv" do
    let [file,modName,decl] := line.splitOn "\t" | throwError "invalid declaration"
    let (data,_region) ← readModuleData file
    let some j := data.constNames.findIdx? (fun n => n.toString == decl) | throwError "missing {decl}"
    let .thmInfo raw := data.constants[j]! | throwError "expected theorem {decl}"
    let some i := env.getModuleIdxFor? raw.name | throwError "not imported {decl}"
    unless env.header.moduleNames[i]! == modName.toName do throwError "wrong owner of {decl}"
    let .thmInfo info ← getConstInfo raw.name | throwError "not a theorem {decl}"
    unless info.levelParams == raw.levelParams && Expr.equal info.type raw.type &&
        Expr.equal info.value raw.value do throwError "import differs for {decl}"
    let copy := Declaration.thmDecl { info with name := `AtlasJoint.freshCopy }
    match env.addDeclCore 0 100000 copy none (doCheck := true) with
    | .error _ => throwError "kernel rejected {decl}"
    | .ok _ => pure ()
    names := names.insert decl info.name
    decls.putStrLn (Json.mkObj [("name",toJson decl),("statement",toJson (← ppExpr info.type).pretty)]).compress
  let output ← IO.FS.Handle.mk "joint.jsonl" .write
  for line in ← IO.FS.lines "steps.tsv" do
    let [a,b,route] := line.splitOn "\t" | throwError "invalid call"
    let some source := names[a]? | throwError "missing origin"
    let some target := names[b]? | throwError "missing target"
    let .thmInfo info ← getConstInfo source | throwError "expected theorem"
    let "value" :: ports := route.splitOn "/" | throwError "expected proof route"
    let arity := (ports.reverse.takeWhile (· == "fn")).length
    let call ← inspectCall info.value (ports.take (ports.length-arity)) target arity
    output.putStrLn call.compress

end AtlasJoint
