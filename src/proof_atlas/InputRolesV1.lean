import Lean
import «ATLAS_MODULE»

open Lean Meta

namespace AtlasInputRoles

-- Keep the syntactic path. Never reduce a result to expose more binders.
partial def collect (type : Expr) (path : String) : MetaM (Array Json) := do
  match type with
  | .forallE name domain body bi =>
    let row := Json.mkObj [
      ("route", toJson (path ++ "/domain")),
      ("name", toJson name.toString),
      ("proposition", toJson (← isProp domain)),
      ("display", toJson (← ppExpr domain).pretty)]
    withLocalDecl name bi domain fun x => do
      return #[row] ++ (← collect (body.instantiate1 x) (path ++ "/body"))
  | .mdata _ e => collect e (path ++ "/expr")
  | .app (.app (.const ``And _) a) b =>
    return (← collect a (path ++ "/fn/arg")) ++ (← collect b (path ++ "/arg"))
  | _ => return #[]

run_meta do
  let info ← getConstInfo (Name.mkSimple "ATLAS_THEOREM")
  let rows ← collect info.type "type"
  IO.println (toJson rows).compress

end AtlasInputRoles
