import Lean
-- Import the replayed module here
open Lean Meta
set_option maxHeartbeats 4000000

namespace ProofAtlasCases

def checkInput (name : Name) (values : Array (Int × Nat)) (locals : List Name) : MetaM Unit := do
  let .thmInfo info ← getConstInfo name | throwError "expected a theorem"
  unless info.levelParams.isEmpty do throwError "unexpected universe parameter"
  let mut proof := mkConst name
  let mut domains : Array String := #[]
  for (num, den) in values do
    let .forallE _ dom _ .default ← inferType proof
      | throwError "expected another explicit numeric parameter"
    if dom.isConstOf ``Nat && num ≥ 0 && den == 1 then
      proof := mkApp proof (mkNatLit num.toNat)
      domains := domains.push "Nat"
    else if dom.isConstOf ``Rat && den > 0 then
      proof := mkApp proof (mkApp2 (mkConst ``Rat.divInt) (mkIntLit num) (mkIntLit den))
      domains := domains.push "Rat"
    else
      throwError "expected Nat or Rat with a compatible input"
  -- Construct the proof independently of any printed representation.
  unless (Kernel.check (← getEnv) {} proof).isOk do throwError "invalid theorem application"
  let type ← inferType proof
  unless type.isAppOfArity ``Iff 2 do throwError "expected a closed equivalence"
  let lhs := type.appFn!.appArg!
  let rhs := type.appArg!
  let target ← deltaExpand rhs locals.contains
  let dec ← mkDecide target
  let .ok b := Kernel.whnf (← getEnv) {} dec | throwError "kernel reduction failed"
  let yes := b.isConstOf ``Bool.true
  unless yes || b.isConstOf ``Bool.false do throwError "indeterminate case"
  let h ← mkDecideProof (if yes then target else mkNot target)
  let result := if yes then mkApp4 (mkConst ``Iff.mpr) lhs rhs proof h else
    mkApp4 (mkConst ``mt) lhs rhs (mkApp3 (mkConst ``Iff.mp) lhs rhs proof) h
  let key ← mkFreshUserName `atlasCase
  addDecl (.thmDecl {name := key, levelParams := [], type := if yes then lhs else mkNot lhs, value := result})
  let axs ← collectAxioms key
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the specialized proof: {ax}"
  IO.println (Json.mkObj [("domains", toJson domains), ("left", toJson (← ppExpr lhs).pretty), ("right", toJson (← ppExpr rhs).pretty),
    ("test", toJson (← ppExpr target).pretty), ("holds", toJson yes), ("axioms", toJson (axs.map Name.toString))]).compress

end ProofAtlasCases
