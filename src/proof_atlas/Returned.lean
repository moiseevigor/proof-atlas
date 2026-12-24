import Lean
-- ATLAS_IMPORTS

open Lean Meta
namespace AtlasReturned
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Apply the original term to fresh symbolic inputs, preserving dependencies.
partial def applyInputs (goal term : Expr) (remaining : Nat) : MetaM String := do
  if remaining == 0 then
    let actual ← inferType term
    unless ← isDefEq actual goal do throwError "different final conclusion"
    return (← ppExpr goal).pretty
  match goal with
  | .letE _ _ value body _ =>
    applyInputs (body.instantiate1 value) term remaining
  | .forallE n t body bi =>
    let .forallE _ required _ _ ← whnf (← inferType term) | throwError "not a function"
    unless ← isDefEq t required do throwError "different input domain {remaining}, {t} expected {required}"
    withLocalDecl n bi t fun x =>
      applyInputs (body.instantiate1 x) (mkApp term x) (remaining - 1)
  | _ => throwError "missing quantified input"

partial def visit (goal term : Expr) (steps : List String) (remaining : Nat) : MetaM Json := do
  match steps with
  | [] =>
    let actual ← inferType term
    unless ← isDefEq actual goal do throwError "different returned type"
    let final ← applyInputs goal term remaining
    return Json.mkObj [("required", toJson (← ppExpr goal).pretty),
      ("inferred", toJson (← ppExpr actual).pretty), ("conclusion", toJson final)]
  | "body" :: rest =>
    match term with
    | .lam n t body bi =>
      let .forallE _ d tail _ := goal | throwError "missing forall"
      unless ← isDefEq d t do throwError "different parameter"
      withLocalDecl n bi t fun x => visit (tail.instantiate1 x) (body.instantiate1 x) rest remaining
    | .letE n t v body nd =>
      withLetDecl n t v (fun x => do
        let mut next := goal
        if let .letE _ d w tail _ := goal then
          unless (← isDefEq d t) && (← isDefEq v w) do throwError "different definition"
          next := tail.instantiate1 x
        visit next (body.instantiate1 x) rest remaining) nd
    | _ => throwError "missing proof binder"
  | "arg" :: "body" :: "body" :: rest =>
    unless term.isAppOfArity ``Exists.casesOn 5 do throwError "unexpected elimination"
    let branch := term.getAppArgs[4]!
    lambdaBoundedTelescope branch 2 fun xs body => do
      unless xs.size == 2 do throwError "missing witness"
      visit goal body rest remaining
  | _ => throwError "unexpected route"

run_meta do
  let env ← getEnv
  let output ← IO.FS.Handle.mk "returned.jsonl" .write
  for line in (← IO.FS.lines "returned.tsv") do
    let [m,a,path,count] := line.splitOn "\t" | throwError "invalid request"
    let some i := env.getModuleIdxFor? a.toName | throwError "unknown declaration"
    unless env.header.moduleNames[i]! == m.toName do throwError "different module"
    let .thmInfo info ← getConstInfo a.toName | throwError "expected theorem"
    let "value" :: steps := path.splitOn "/" | throwError "invalid proof route"
    let some remaining := count.toNat? | throwError "invalid count"
    let result ← do
      try visit info.type info.value steps remaining
      catch ex => throwError "{a}: {ex.toMessageData}"
    output.putStrLn result.compress
end AtlasReturned
