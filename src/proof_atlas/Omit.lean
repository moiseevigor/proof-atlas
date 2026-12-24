import Lean
-- ATLAS_IMPORTS

open Lean Meta
namespace AtlasOmit
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Keep all earlier binders. Under the deleted binder, index 0 must be absent
-- and all higher loose indices must move one step toward their binders.
def removeAt (term : Expr) (position : Nat) (statement : Bool) : MetaM Expr := do
  unless (if statement then term.isForall else term.isLambda) do
    throwError "expected paired forall and lambda"
  let body := term.bindingBody!
  match position with
  | 0 =>
    if body.hasLooseBVar 0 then throwError "input still occurs"
    return body.lowerLooseBVars 1 1
  | n+1 =>
    let inner ← removeAt body n statement
    if statement then return term.updateForallE! term.bindingDomain! inner
    return term.updateLambdaE! term.bindingDomain! inner

run_meta do
  let env ← getEnv
  let output ← IO.FS.Handle.mk "omissions.jsonl" .write
  for line in (← IO.FS.lines "omissions.tsv") do
    let [m, a, pos] := line.splitOn "\t" | throwError "invalid request"
    let some n := pos.toNat? | throwError "bad position"
    let some i := env.getModuleIdxFor? a.toName | throwError "unknown theorem"
    unless env.header.moduleNames[i]! == m.toName do throwError "incorrect module"
    let .thmInfo info ← getConstInfo a.toName | throwError "expected theorem"
    let type ← removeAt info.type n true
    let value ← removeAt info.value n false
    forallBoundedTelescope info.type (some (n+1)) fun xs _ => do
      unless ← isProp (← inferType xs[n]!) do throwError "not a hypothesis"
    let decl := Declaration.thmDecl { info with name := `AtlasOmit.test, type, value }
    match env.addDeclCore 0 100000 decl none (doCheck := true) with
    | .error _ => throwError "kernel rejected omission from {a}"
    | .ok _ =>
      output.putStrLn (Json.mkObj [("original", toJson (← ppExpr info.type).pretty),
        ("without", toJson (← ppExpr type).pretty)]).compress
end AtlasOmit
