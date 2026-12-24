import Lean
-- ATLAS_IMPORTS

open Lean Meta Elab Term

namespace AtlasGrid
set_option maxHeartbeats 2000000

-- Compute the proposed side. Each equivalence is then proved separately by the kernel.
private def verdict (p : Expr) : MetaM Expr := do
  let b ← withTransparency .all <| whnf (← mkDecide p)
  if b.isConstOf ``Bool.true then return mkIff p (mkConst ``True)
  if b.isConstOf ``Bool.false then return mkIff p (mkConst ``False)
  throwError "could not decide {p}"

elab "atlasGrid% " owner:ident target:ident "[" args:term,* "]" : term => do
  let env ← getEnv
  let some i := env.getModuleIdxFor? target.getId | throwError "expected imported target"
  unless env.header.moduleNames[i]! == owner.getId do throwError "unexpected module"
  let .thmInfo info ← getConstInfo target.getId | throwError "expected theorem"
  unless info.levelParams.isEmpty do throwError "expected monomorphic theorem"
  let mut goal := info.type
  let values := args.getElems
  let mut count := 0
  let mut conditions := #[]
  while goal.isForall do
    let domain := goal.bindingDomain!
    let body := goal.bindingBody!
    if ← isProp domain then
      if body.hasLooseBVar 0 then throwError "later term depends on a proof"
      conditions := conditions.push (← verdict domain)
      goal := body.lowerLooseBVars 1 1
    else
      if count >= values.size then throwError "missing value"
      let v ← elabTermEnsuringType values[count]! domain
      synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      if v.hasMVar || v.hasFVar then throwError "expected closed value"
      goal := body.instantiate1 v
      count := count + 1
  unless count == values.size && (← isProp goal) do throwError "unexpected arguments or conclusion"
  return conditions.foldr mkAnd (← verdict goal)

def readRow (name : Name) : MetaM Json := do
  let .thmInfo info ← getConstInfo name | throwError "expected theorem"
  if (← getEnv).getModuleIdxFor? name |>.isSome then throwError "expected local certificate"
  let axioms ← collectAxioms name
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"
  let mut rest := info.type
  let mut cells := #[]
  repeat
    let more := rest.isAppOfArity ``And 2
    let p := if more then rest.getAppArgs[0]! else rest
    unless p.isAppOfArity ``Iff 2 do throwError "expected equivalence"
    let b := p.getAppArgs[1]!
    unless b.isConstOf ``True || b.isConstOf ``False do throwError "expected truth value"
    cells := cells.push (Json.mkObj [("holds", toJson (b.isConstOf ``True)),
      ("proposition", toJson (← ppExpr p.getAppArgs[0]!).pretty)])
    unless more do break
    rest := rest.getAppArgs[1]!
  return Json.mkObj [("name",toJson name.toString),("cells",toJson cells),
    ("axioms",toJson (axioms.map Name.toString))]

end AtlasGrid
