import Lean
-- ATLAS_IMPORTS

-- ATLAS_PROOF

open Lean Meta
namespace AtlasAlternative
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def substitute (owner target old replacement fresh : Name) (arity : Nat) : MetaM Json := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? target | throwError "expected imported target"
  unless env.header.moduleNames[idx]! == owner do throwError "wrong target module"
  let .thmInfo info ← getConstInfo target | throwError "expected theorem"
  let .thmInfo alt ← getConstInfo replacement | throwError "expected replacement theorem"
  if (env.getModuleIdxFor? replacement).isSome || info.value.getUsedConstants.contains replacement then
    throwError "expected fresh local replacement"
  unless alt.levelParams.isEmpty do throwError "expected a monomorphic replacement"
  let value := info.value.replace fun e =>
    if e.isAppOfArity old arity then some (mkConst replacement) else none
  unless value.getUsedConstants.contains replacement && !(value.getUsedConstants.contains old)
      && info.value.getUsedConstants.contains old do throwError "incomplete substitution"
  let decl := Declaration.thmDecl { info with name := fresh, value }
  match env.addDeclCore 0 100000 decl none (doCheck := true) with
  | .error _ => throwError "kernel rejected substitution in {target}"
  | .ok updated => setEnv updated
  let before ← collectAxioms target
  let after ← collectAxioms fresh
  return Json.mkObj [("target",toJson target.toString),("before",toJson (before.map Name.toString)),
    ("after",toJson (after.map Name.toString)),("statement",toJson (← ppExpr info.type).pretty)]

end AtlasAlternative
