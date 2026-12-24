import Lean
-- ATLAS_IMPORTS

open Lean Meta
namespace AtlasCallTypes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Traverse one occurrence in its own local context, opening only body ports.
partial def visit (e : Expr) (steps : List String) (target : Name) (arity : Nat) :
    MetaM (Array Json) := do
  match steps with
  | [] =>
    let args := e.getAppArgs
    let mut f := e.getAppFn
    unless f.isConstOf target && args.size == arity do throwError "different called constant or arity"
    let mut rows := #[]
    for arg in args do
      let .forallE _ expected _ _ ← whnf (← inferType f) | throwError "expected function"
      let actual ← inferType arg
      unless ← isDefEq expected actual do throwError "different argument type for {target}"
      rows := rows.push (Json.mkObj [
        ("expected", toJson (← ppExpr expected).pretty),
        ("actual", toJson (← ppExpr actual).pretty)])
      f := mkApp f arg
    return rows
  | port :: rest =>
    let next := fun x => visit x rest target arity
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
  let output ← IO.FS.Handle.mk "calls.jsonl" .write
  let env ← getEnv
  for line in (← IO.FS.lines "calls.tsv") do
    let [m, a, n, b, route] := line.splitOn "\t" | throwError "invalid call"
    for (mod, decl) in [(m,a),(n,b)] do
      let some i := env.getModuleIdxFor? decl.toName | throwError "missing {decl}"
      unless env.header.moduleNames[i]! == mod.toName do throwError "wrong owner of {decl}"
    let .thmInfo info ← getConstInfo a.toName | throwError "expected caller theorem"
    let "value" :: ports := route.splitOn "/" | throwError "expected proof route"
    let arity := (ports.reverse.takeWhile (· == "fn")).length
    let rows ← visit info.value (ports.take (ports.length-arity)) b.toName arity
    output.putStrLn (toJson rows).compress
end AtlasCallTypes
