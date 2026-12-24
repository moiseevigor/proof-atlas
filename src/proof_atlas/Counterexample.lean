import Lean
-- ATLAS_IMPORTS

open Lean Meta Elab Term in
/-- Specialize data parameters, negate one hypothesis, keep the others and negate the conclusion. -/
elab "atlasFailure% " owner:ident target:ident drop:num binder:ident "[" args:term,* "]" : term => do
  let env ← getEnv
  let some i := env.getModuleIdxFor? target.getId | throwError "expected imported target"
  unless env.header.moduleNames[i]! == owner.getId do throwError "unexpected module"
  let .thmInfo info ← getConstInfo target.getId | throwError "expected theorem"
  unless info.levelParams.isEmpty do throwError "expected monomorphic theorem"
  let mut goal := info.type
  let values := args.getElems
  let mut count := 0
  let mut pos := 0
  let mut conditions := #[]
  let mut removed := false
  while goal.isForall do
    let domain := goal.bindingDomain!
    let body := goal.bindingBody!
    if ← isProp domain then
      if body.hasLooseBVar 0 then throwError "later term depends on a proof"
      if pos == drop.getNat then
        unless goal.bindingName! == binder.getId do throwError "unexpected hypothesis"
        removed := true
        conditions := conditions.push (mkNot domain)
      else
        conditions := conditions.push domain
      goal := body.lowerLooseBVars 1 1
    else
      if count >= values.size then throwError "missing value"
      let v ← elabTermEnsuringType values[count]! domain
      synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      if v.hasMVar || v.hasFVar then throwError "expected closed value"
      goal := body.instantiate1 v
      count := count + 1
    pos := pos + 1
  unless count == values.size && removed do throwError "wrong parameters or hypothesis"
  unless ← isProp goal do throwError "expected proposition"
  return conditions.foldr (fun p rest => mkAnd p rest) (mkNot goal)

open Lean Meta in
private def failureResult (name : Name) : MetaM Json := do
  let .thmInfo info ← getConstInfo name | throwError "expected theorem"
  if (← getEnv).getModuleIdxFor? name |>.isSome then throwError "expected local certificate"
  let axioms ← collectAxioms name
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unexpected axiom {a}"
  return Json.mkObj [("name",toJson name.toString),("type",toJson (← ppExpr info.type).pretty),
    ("axioms",toJson (axioms.map Name.toString))]
