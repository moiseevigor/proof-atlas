
namespace AtlasRule
open Lean Meta Elab Term

-- Rebuild the telescope, retaining unknown parameters and exactly the requested hypotheses.
private partial def specialize (goal : Expr) (values : Array Term)
    (keep : Array Nat) (i j : Nat) : TermElabM Expr := do
  unless goal.isForall do
    unless i == values.size && keep.all (· < j) && (← isProp goal) do
      throwError "invalid selection"
    return goal
  let domain := goal.bindingDomain!
  let body := goal.bindingBody!
  let prop ← isProp domain
  if prop then
    if body.hasLooseBVar 0 then throwError "proof-dependent binder"
    unless keep.contains j do
      return ← specialize (body.lowerLooseBVars 1 1) values keep i (j+1)
  else
    if i >= values.size then throwError "missing choice"
    unless values[i]!.raw.isOfKind ``Lean.Parser.Term.hole do
      let arg ← elabTermEnsuringType values[i]! domain
      synthesizeSyntheticMVarsNoPostponing
      let arg ← instantiateMVars arg
      if arg.hasMVar || arg.hasFVar then throwError "expected closed choice"
      return ← specialize (body.instantiate1 arg) values keep (i+1) j
  withLocalDeclD goal.bindingName! domain fun arg => do
    let rest ← specialize (body.instantiate1 arg) values keep
      (if prop then i else i+1) (if prop then j+1 else j)
    mkForallFVars #[arg] rest

elab "atlasRule% " target:ident "[" values:term,* "]" "[" keep:num,* "]" : term => do
  let .thmInfo info ← getConstInfo target.getId | throwError "expected theorem"
  unless ((← getEnv).getModuleIdxFor? target.getId).isSome && info.levelParams.isEmpty do
    throwError "expected imported monomorphic theorem"
  specialize info.type values.getElems (keep.getElems.map (·.getNat)) 0 0

def describe (question : Name) (proof : Option Name) : MetaM Unit := do
  let .defnInfo decl ← getConstInfo question | throwError "missing question"
  let mut axioms := #[]
  if let some name := proof then
    axioms ← collectAxioms name
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom {a}"
  let rows ← IO.FS.readFile "results.json"
  let .ok data := Json.parse rows | throwError "invalid grid"
  let result := Json.mkObj [("rows",data), ("statement",toJson (← ppExpr decl.value).pretty),
    ("axioms",toJson (axioms.map Name.toString))]
  IO.FS.writeFile "results.json" result.compress
end AtlasRule
