import Lean
-- ATLAS_IMPORTS

private def explicitInputs : Lean.Expr → Lean.Expr
  | .lam n t b _ => .lam n t (explicitInputs b) .default
  | e => e

open Lean Meta Elab Term in
/-- Abstract exactly the parameters used by the selected forall domain. -/
elab "atlasDomain% " mod:ident decl:ident idx:num binder:ident : term => do
  let .thmInfo info ← getConstInfo decl.getId | throwError "expected theorem"
  let env ← getEnv
  let some i := env.getModuleIdxFor? decl.getId | throwError "expected imported theorem"
  unless env.header.moduleNames[i]! == mod.getId do throwError "unexpected module"
  let n := idx.getNat
  forallBoundedTelescope info.type (some n) fun xs body => do
    unless xs.size == n do throwError "missing outer inputs"
    let .forallE name domain _ _ := body | throwError "missing input"
    unless name == binder.getId do throwError "unexpected binder {name}"
    unless ← isProp domain do throwError "expected hypothesis"
    return explicitInputs (← mkLambdaFVars xs domain (usedOnly := true))

open Lean Meta in
private def atlasResult (decl : Name) (aliases : List Name) : MetaM Json := do
  let .thmInfo info ← getConstInfo decl | throwError "expected theorem"
  if (← getEnv).getModuleIdxFor? decl |>.isSome then throwError "imported result"
  let axioms ← collectAxioms decl
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unexpected axiom {a}"
  let used := aliases.filter fun a => info.type.getUsedConstants.contains a
  return Json.mkObj [("name", toJson decl.toString), ("type", toJson (← ppExpr info.type).pretty),
    ("aliases", toJson (used.map Name.toString)), ("axioms", toJson (axioms.map Name.toString))]
